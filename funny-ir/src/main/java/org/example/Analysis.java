package org.example;

import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.example.Analysis.*;
import org.example.IR.*;
import org.example.IRGen.*;
import org.example.Interpreters.*;
import org.example.Optimizer.*;

public final class Analysis {
    private Analysis() {}

    public static final class Liveness {
        public final Map<Block, Set<Reg>> in = new HashMap<Block, Set<Reg>>();
        public final Map<Block, Set<Reg>> out = new HashMap<Block, Set<Reg>>();

        private Liveness() {}

        public static Liveness compute(IRFunction f) {
            Cfg.rebuildEdges(f);
            Liveness lv = new Liveness();
            Map<Block, Set<Reg>> use = new HashMap<Block, Set<Reg>>();
            Map<Block, Set<Reg>> def = new HashMap<Block, Set<Reg>>();
            for (Block b : f.blocks) {
                Set<Reg> u = new HashSet<Reg>(), d = new HashSet<Reg>();
                for (Instr in : b.instrs) {
                    for (Reg r : in.uses()) if (!d.contains(r)) u.add(r);
                    d.addAll(in.dsts);
                }
                use.put(b, u);
                def.put(b, d);
                lv.in.put(b, new HashSet<Reg>());
                lv.out.put(b, new HashSet<Reg>());
            }
            boolean changed = true;
            while (changed) {
                changed = false;
                for (int i = f.blocks.size() - 1; i >= 0; i--) {
                    Block b = f.blocks.get(i);
                    Set<Reg> o = lv.out.get(b);
                    for (Block s : b.succs) if (o.addAll(lv.in.get(s))) changed = true;
                    Set<Reg> n = new HashSet<Reg>(o);
                    n.removeAll(def.get(b));
                    n.addAll(use.get(b));
                    if (!n.equals(lv.in.get(b))) {
                        lv.in.put(b, n);
                        changed = true;
                    }
                }
            }
            return lv;
        }
    }

    public static final class RegAlloc {
        private RegAlloc() {}

        public static final class Allocation {
            public final Map<Reg, Set<Reg>> graph = new LinkedHashMap<Reg, Set<Reg>>();
            public final Map<Reg, Integer> color = new LinkedHashMap<Reg, Integer>();
            public int intColors, arrayColors;
            public int edges;

            public int colors() {
                return intColors + arrayColors;
            }

            public String toText() {
                StringBuilder sb = new StringBuilder();
                sb.append("interference graph (").append(graph.size()).append(" nodes, ").append(edges).append(" edges):\n");
                for (Map.Entry<Reg, Set<Reg>> e : graph.entrySet()) {
                    List<String> ns = new ArrayList<String>();
                    for (Reg r : e.getValue()) ns.add(r.name);
                    Collections.sort(ns);
                    sb.append("  ").append(e.getKey().name).append(" : ").append(ns).append("\n");
                }
                sb.append("coloring: int colors=").append(intColors).append(", int[] colors=").append(arrayColors).append("\n");
                for (Map.Entry<Reg, Integer> e : color.entrySet())
                    sb.append("  ").append(e.getKey().name).append(" -> ").append(e.getKey().type == IrType.INT ? "i" : "a").append(e.getValue()).append("\n");
                return sb.toString();
            }

            public String toJson() {
                StringBuilder sb = new StringBuilder("{\"intColors\": " + intColors + ", \"arrayColors\": " + arrayColors + ", \"edges\": " + edges + ", \"slots\": {");
                boolean first = true;
                for (Map.Entry<Reg, Integer> e : color.entrySet()) {
                    if (!first) sb.append(", ");
                    first = false;
                    sb.append("\"").append(e.getKey().name).append("\": \"").append(e.getKey().type == IrType.INT ? "i" : "a").append(e.getValue()).append("\"");
                }
                return sb.append("}}").toString();
            }

            public String toDot(String name) {
                StringBuilder sb = new StringBuilder("graph \"interference_" + name + "\" {\n  node [style=filled, fontname=\"Courier\"];\n");
                String[] pal = {"#ff9999", "#99ccff", "#99ff99", "#ffe599", "#d9b3ff", "#ffb366", "#b3ffff", "#e6e6e6"};
                for (Reg r : graph.keySet()) {
                    int c = color.get(r);
                    sb.append("  \"").append(r.name).append("\" [label=\"").append(r.name).append("\\n").append(r.type == IrType.INT ? "i" : "a").append(c)
                            .append("\", fillcolor=\"").append(pal[c % pal.length]).append("\"").append(r.type == IrType.ARRAY ? ", shape=box" : "").append("];\n");
                }
                Set<String> seen = new HashSet<String>();
                for (Map.Entry<Reg, Set<Reg>> e : graph.entrySet())
                    for (Reg o : e.getValue()) {
                        String a = e.getKey().name, b = o.name;
                        String k = a.compareTo(b) < 0 ? a + "|" + b : b + "|" + a;
                        if (seen.add(k)) sb.append("  \"").append(a).append("\" -- \"").append(b).append("\";\n");
                    }
                return sb.append("}\n").toString();
            }
        }

        private static void edge(Allocation al, Reg a, Reg b) {
            if (a.equals(b) || a.type != b.type) return;
            if (al.graph.get(a).add(b)) {
                al.graph.get(b).add(a);
                al.edges++;
            }
        }

        public static Allocation allocate(IRFunction f) {
            Cfg.rebuildEdges(f);
            Liveness lv = Liveness.compute(f);
            Allocation al = new Allocation();
            Set<Reg> nodes = new LinkedHashSet<Reg>(f.params);
            nodes.addAll(f.returns);
            for (Block b : f.blocks) for (Instr in : b.instrs) {
                nodes.addAll(in.dsts); nodes.addAll(in.uses());
            }
            for (Reg r : nodes) al.graph.put(r, new LinkedHashSet<Reg>());

            for (int i = 0; i < f.params.size(); i++)
                for (int j = i + 1; j < f.params.size(); j++) edge(al, f.params.get(i), f.params.get(j));

            for (Block b : f.blocks) {
                Set<Reg> live = new HashSet<Reg>(lv.out.get(b));
                for (int i = b.instrs.size() - 1; i >= 0; i--) {
                    Instr in = b.instrs.get(i);
                    Reg movSrc = (in.op == Instr.Op.MOV && in.arg(0) instanceof Reg) ? (Reg) in.arg(0) : null;
                    for (Reg d : in.dsts) {
                        for (Reg l : live) if (!l.equals(movSrc)) edge(al, d, l);
                        for (Reg d2 : in.dsts) edge(al, d, d2);
                    }
                    live.removeAll(in.dsts);
                    live.addAll(in.uses());
                }
                List<Reg> li = new ArrayList<Reg>(lv.in.get(b));
                for (int i = 0; i < li.size(); i++) for (int j = i + 1; j < li.size(); j++) edge(al, li.get(i), li.get(j));
            }

            int[] pi = {0, 0};
            for (Reg p : f.params) {
                int k = p.type == IrType.INT ? 0 : 1;
                al.color.put(p, pi[k]++);
            }
            List<Reg> order = new ArrayList<Reg>();
            for (Reg r : al.graph.keySet()) if (!al.color.containsKey(r)) order.add(r);
            final Map<Reg, Set<Reg>> g = al.graph;
            Collections.sort(order, new Comparator<Reg>() {
                public int compare(Reg x, Reg y) {
                    return g.get(y).size() - g.get(x).size();
                }
            });
            int maxInt = pi[0] - 1, maxArr = pi[1] - 1;
            for (Reg r : order) {
                Set<Integer> used = new HashSet<Integer>();
                for (Reg n : al.graph.get(r)) {
                    Integer c = al.color.get(n); if (c != null) used.add(c);
                }
                int c = 0;
                while (used.contains(c)) c++;
                al.color.put(r, c);
            }
            for (Map.Entry<Reg, Integer> e : al.color.entrySet()) {
                if (e.getKey().type == IrType.INT) maxInt = Math.max(maxInt, e.getValue());
                else maxArr = Math.max(maxArr, e.getValue());
            }
            al.intColors = maxInt + 1;
            al.arrayColors = maxArr + 1;
            return al;
        }

        public static Map<String, Allocation> allocate(IRProgram p) {
            Map<String, Allocation> m = new LinkedHashMap<String, Allocation>();
            for (IRFunction f : p.functions.values()) m.put(f.name, allocate(f));
            return m;
        }
    }

    public static final class Metrics {
        public final int instrs, blocks, temps, intColors, arrayColors;

        private Metrics(int i, int b, int t, int ic, int ac) {
            instrs = i;
            blocks = b;
            temps = t;
            intColors = ic;
            arrayColors = ac;
        }

        public int colors() {
            return intColors + arrayColors;
        }

        public static Metrics of(IRFunction f) {
            RegAlloc.Allocation a = RegAlloc.allocate(f);
            return new Metrics(f.instrCount(), f.blocks.size(), f.temps().size(), a.intColors, a.arrayColors);
        }

        public static String table(IRProgram before, IRProgram after) {
            StringBuilder sb = new StringBuilder();
            sb.append(String.format("%-14s %17s %13s %13s %13s%n", "function", "instrs", "blocks", "temps", "colors"));
            int[] tot = new int[8];
            for (Map.Entry<String, IRFunction> e : before.functions.entrySet()) {
                Metrics b = of(e.getValue()), a = of(after.functions.get(e.getKey()));
                sb.append(String.format("%-14s %8d -> %-6d %5d -> %-5d %5d -> %-5d %5d -> %-5d%n", e.getKey(),
                        b.instrs, a.instrs, b.blocks, a.blocks, b.temps, a.temps, b.colors(), a.colors()));
                tot[0] += b.instrs; tot[1] += a.instrs; tot[2] += b.blocks; tot[3] += a.blocks;
                tot[4] += b.temps; tot[5] += a.temps; tot[6] += b.colors(); tot[7] += a.colors();
            }
            sb.append(String.format("%-14s %8d -> %-6d %5d -> %-5d %5d -> %-5d %5d -> %-5d%n", "TOTAL",
                    tot[0], tot[1], tot[2], tot[3], tot[4], tot[5], tot[6], tot[7]));
            return sb.toString();
        }
    }
}

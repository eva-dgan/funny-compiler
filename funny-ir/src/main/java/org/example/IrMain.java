package org.example;

import java.io.File;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.example.Analysis.*;
import org.example.IR.*;
import org.example.IRGen.*;
import org.example.Interpreters.*;
import org.example.Optimizer.*;

public final class IrMain {
    public static void main(String[] args) throws Exception {
        Set<Optimizer.Pass> passes = Optimizer.all();
        boolean json = false, before = false, after = false, alloc = false, metrics = false, asserts = true;
        String file = null, dot = null, runFn = null;
        List<String> runArgs = new ArrayList<String>();
        for (int i = 0; i < args.length; i++) {
            String a = args[i];
            if (a.equals("--opt")) { passes = Optimizer.parse(args[++i]); }
            else if (a.equals("--no-opt")) passes = Optimizer.none();
            else if (a.equals("--json")) json = true;
            else if (a.equals("--before")) before = true;
            else if (a.equals("--after")) after = true;
            else if (a.equals("--alloc")) alloc = true;
            else if (a.equals("--metrics")) metrics = true;
            else if (a.equals("--dot")) dot = args[++i];
            else if (a.equals("--no-asserts")) asserts = false;
            else if (a.equals("--run")) {
                runFn = args[++i];
                while (i + 1 < args.length && !args[i + 1].startsWith("--") && !args[i + 1].endsWith(".funny")) runArgs.add(args[++i]);
            } else file = a;
        }
        if (!before && !after && !alloc && !metrics && dot == null && runFn == null) after = true;

        String src = file != null
                ? new String(Files.readAllBytes(Paths.get(file)), StandardCharsets.UTF_8)
                : new String(readAll(System.in), StandardCharsets.UTF_8);
        Pipeline p;
        try {
            p = Pipeline.build(src, asserts);
        } catch (Pipeline.FrontendError e) {
            System.err.println(e.getMessage());
            System.exit(1);
            return;
        }
        IRProgram opt = p.ir.copy();
        Map<String, Optimizer.Stats> stats = Optimizer.optimize(opt, passes);

        if (before) section(json ? IRPrinter.json(p.ir, null) : IRPrinter.text(p.ir), "IR before optimization", json);
        if (after) section(json ? IRPrinter.json(opt, alloc ? RegAlloc.allocate(opt) : null) : IRPrinter.text(opt), "IR after optimization " + passes, json);
        if (alloc && !json) for (Map.Entry<String, RegAlloc.Allocation> e : RegAlloc.allocate(opt).entrySet())
            System.out.println("== " + e.getKey() + "\n" + e.getValue().toText());
        if (metrics) {
            System.out.print(Metrics.table(p.ir, opt));
            for (Map.Entry<String, Optimizer.Stats> e : stats.entrySet())
                System.out.println("  " + e.getKey() + ": rewrites " + e.getValue().changes + ", iterations " + e.getValue().iterations);
        }
        if (dot != null) {
            File d = new File(dot);
            d.mkdirs();
            for (IRFunction f : opt.functions.values()) {
                write(new File(d, "cfg_" + f.name + ".dot"), Cfg.toDot(f));
                write(new File(d, "conflicts_" + f.name + ".dot"), RegAlloc.allocate(f).toDot(f.name));
            }
            System.err.println("DOT files written to " + d);
        }
        if (runFn != null) {
            List<Object> av = new ArrayList<Object>();
            for (String s : runArgs) av.add(parseArg(s));
            Exec.Result r0 = new IRInterpreter(p.ir, 50000000L).run(runFn, av);
            Exec.Result r1 = new IRInterpreter(opt, 50000000L).run(runFn, av);
            Exec.Result r2 = new AstInterpreter(p.ast, p.types, asserts, 50000000L).run(runFn, av);
            System.out.println("AST interpreter : " + r2);
            System.out.println("IR  (before)    : " + r0 + "   [" + r0.steps + " steps]");
            System.out.println("IR  (after)     : " + r1 + "   [" + r1.steps + " steps]");
            boolean same = r0.sameAs(r1) && r0.sameAs(r2);
            System.out.println(same ? "OK: results agree" : "MISMATCH!");
            if (!same) System.exit(2);
        }
    }

    private static byte[] readAll(java.io.InputStream in) throws IOException {
        java.io.ByteArrayOutputStream buf = new java.io.ByteArrayOutputStream();
        byte[] chunk = new byte[4096];
        for (int n; (n = in.read(chunk)) > 0; ) buf.write(chunk, 0, n);
        return buf.toByteArray();
    }

    static Object parseArg(String s) {
        s = s.trim();
        if (s.startsWith("[")) {
            String body = s.substring(1, s.length() - 1).trim();
            if (body.isEmpty()) return new int[0];
            String[] parts = body.split(",");
            int[] a = new int[parts.length];
            for (int i = 0; i < a.length; i++) a[i] = Integer.parseInt(parts[i].trim());
            return a;
        }
        return Integer.parseInt(s);
    }

    private static void section(String body, String title, boolean json) {
        if (!json) System.out.println("; ===== " + title + " =====");
        System.out.println(body);
    }

    private static void write(File f, String s) throws IOException {
        Files.write(f.toPath(), s.getBytes(StandardCharsets.UTF_8));
    }
}

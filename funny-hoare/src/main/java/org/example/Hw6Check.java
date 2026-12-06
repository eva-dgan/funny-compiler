package org.example;

import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import org.example.IRGen.Pipeline;
import org.example.Interpreters.Exec;
import org.example.Interpreters.IRInterpreter;

public final class Hw6Check {
    static int total = 0, failed = 0;

    static void check(String name, boolean ok) {
        total++;
        if (!ok) {
            failed++; System.out.println("FAIL: " + name);
        }
    }

    static boolean imp(boolean a, boolean b) {
        return !a || b;
    }

    static Exec.Result run(Pipeline p, String fn, Object... args) {
        return new IRInterpreter(p.ir, 1000000L).run(fn, new ArrayList<Object>(Arrays.asList(args)));
    }

    static void partA(String src) throws Exception {
        Pipeline p = Pipeline.build(src, true);
        int n1 = 0, n2 = 0, n3 = 0, n4 = 0;
        for (int a = -6; a <= 6; a++) for (int b = -6; b <= 6; b++) {
            int r = (Integer) run(p, "max2", a, b).values.get(0);
            check("max2 post " + a + "," + b, r >= a && r >= b && (r == a || r == b)); n1++;
        }
        for (int n = 0; n <= 1000; n += (n < 50 ? 1 : 37)) {
            int r = (Integer) run(p, "sum", n).values.get(0);
            check("sum post n=" + n, 2 * r == n * (n + 1)); n2++;
        }
        for (int a = 0; a <= 60; a++) for (int b = 1; b <= 12; b++) {
            List<Object> v = run(p, "divmod", a, b).values;
            int q = (Integer) v.get(0), r = (Integer) v.get(1);
            check("divmod post " + a + "," + b, a == q * b + r && 0 <= r && r < b); n3++;
        }
        for (int len = 1; len <= 5; len++) {
            int cnt = 1; for (int i = 0; i < len; i++) cnt *= 4;
            for (int code = 0; code < cnt; code++) {
                int[] v = new int[len]; int c = code;
                for (int i = 0; i < len; i++) { v[i] = c % 4 - 2; c /= 4; }
                int m = (Integer) run(p, "maxArr", (Object) v.clone()).values.get(0);
                boolean all = true, some = false;
                for (int x : v) { all &= x <= m; some |= x == m; }
                check("maxArr post " + Arrays.toString(v), all && some); n4++;
            }
        }
        System.out.println("A. Funny functions run through the project pipeline, requires => ensures: max2 " + n1 + ", sum " + n2 + ", divmod " + n3 + ", maxArr " + n4 + " inputs");
    }

    static boolean sumI(int n, int i, int r) {
        return 1 <= i && i <= n + 1 && 2 * r == (i - 1) * i;
    }
    static boolean sumWpBody(int n, int i, int r) {
        return 1 <= i + 1 && i + 1 <= n + 1 && 2 * (r + i) == i * (i + 1);
    }

    static void partBsum() {
        int before = total;
        for (int n = -3; n <= 30; n++) {
            boolean pre = n >= 0 && n <= 1000;
            boolean wpInit = n >= 0;
            check("sum init-subst n=" + n, wpInit == sumI(n, 1, 0));
            check("sum init n=" + n, imp(pre, wpInit));
            for (int i = -3; i <= 35; i++) for (int r = -100; r <= 700; r++) {
                boolean cond = i <= n;
                check("sum subst", sumWpBody(n, i, r) == sumI(n, i + 1, r + i));
                check("sum step", imp(sumI(n, i, r) && cond, sumWpBody(n, i, r)));
                check("sum exit", imp(sumI(n, i, r) && !cond, 2 * r == n * (n + 1)));
                if (sumI(n, i, r) && cond) {
                    int v0 = n + 1 - i, v1 = n + 1 - (i + 1);
                    check("sum variant", v0 >= 0 && v1 < v0);
                }
            }
        }
        System.out.println("B. sum: conditions checked: " + (total - before));
    }

    static boolean dmI(int a, int b, int q, int r) {
        return a == q * b + r && r >= 0 && b > 0;
    }
    static boolean dmWpBody(int a, int b, int q, int r) {
        return a == q * b + r && r >= b && b > 0;
    }

    static void partBdivmod() {
        int before = total;
        for (int a = -3; a <= 30; a++) for (int b = -3; b <= 8; b++) {
            boolean pre = a >= 0 && b > 0;
            boolean wpInit = a >= 0 && b > 0;
            check("divmod init-subst", wpInit == dmI(a, b, 0, a));
            check("divmod init", imp(pre, wpInit));
            for (int q = -3; q <= 35; q++) for (int r = -10; r <= 35; r++) {
                boolean cond = r >= b;
                check("divmod subst", dmWpBody(a, b, q, r) == dmI(a, b, q + 1, r - b));
                check("divmod step", imp(dmI(a, b, q, r) && cond, dmWpBody(a, b, q, r)));
                check("divmod exit", imp(dmI(a, b, q, r) && !cond, a == q * b + r && 0 <= r && r < b));
                if (dmI(a, b, q, r) && cond) check("divmod variant r", r >= 0 && r - b < r);
            }
        }
        System.out.println("B. divmod: conditions checked: " + (total - before));
    }

    static boolean maxI(int[] v, int m, int i) {
        if (!(1 <= i && i <= v.length)) return false;
        boolean all = true, some = false;
        for (int k = 0; k < i; k++) { all &= v[k] <= m; some |= v[k] == m; }
        return all && some;
    }

    static boolean maxPost(int[] v, int m) {
        boolean all = true, some = false;
        for (int x : v) { all &= x <= m; some |= x == m; }
        return all && some;
    }

    static boolean maxWpBody(int[] v, int m, int i) {
        if (!(0 <= i && i < v.length)) return false;
        return imp(v[i] > m, maxI(v, v[i], i + 1)) && imp(!(v[i] > m), maxI(v, m, i + 1));
    }

    static void partBmax() {
        int before = total;
        for (int len = 1; len <= 4; len++) {
            int c0 = 1; for (int i = 0; i < len; i++) c0 *= 5;
            for (int code = 0; code < c0; code++) {
                int[] v = new int[len]; int c = code;
                for (int i = 0; i < len; i++) { v[i] = c % 5 - 2; c /= 5; }
                check("maxArr init-subst " + Arrays.toString(v), maxI(v, v[0], 1));
                for (int m = -3; m <= 3; m++) for (int i = -1; i <= 6; i++) {
                    boolean cond = i < v.length;
                    if (cond && maxI(v, m, i)) {
                        int[] after = {m};
                        if (v[i] > m) after[0] = v[i];
                        check("maxArr subst", maxWpBody(v, m, i) == maxI(v, after[0], i + 1));
                        check("maxArr step", maxWpBody(v, m, i));
                        int v0 = v.length - i, v1 = v.length - (i + 1);
                        check("maxArr variant", v0 >= 0 && v1 < v0);
                    }
                    check("maxArr exit", imp(maxI(v, m, i) && !cond, maxPost(v, m)));
                }
            }
        }
        System.out.println("B. maxArr: conditions checked: " + (total - before));
    }

    static void partC() {
        String ce = null;
        search1:
        for (int n = 0; n <= 5; n++) for (int i = 1; i <= 9; i++) for (int r = 0; r <= 50; r++) {
            boolean weak = 1 <= i && 2 * r == (i - 1) * i;
            if (weak && !(i <= n) && !(2 * r == n * (n + 1))) { ce = "n=" + n + ", i=" + i + ", r=" + r; break search1; }
        }
        System.out.println("C1. sum, invariant without i <= n + 1: exit condition fails at " + ce);
        check("C1 counterexample found", ce != null);

        String ce2 = null;
        for (int n = 0; n <= 3 && ce2 == null; n++) if (!(1 <= 1 && 1 <= n + 1 && 2 * 0 == 1 * 2)) ce2 = "n=" + n + " (i=1, r=0: 2*0 != 1*2)";
        System.out.println("C2. sum, invariant 2r == i(i+1): fails on loop entry, e.g. at " + ce2);
        check("C2 counterexample found", ce2 != null);

        String ce3 = null;
        search3:
        for (int len = 1; len <= 3; len++) {
            int c0 = 1; for (int i = 0; i < len; i++) c0 *= 3;
            for (int code = 0; code < c0; code++) {
                int[] v = new int[len]; int c = code;
                for (int i = 0; i < len; i++) { v[i] = c % 3 - 1; c /= 3; }
                for (int m = -2; m <= 2; m++) for (int i = 1; i < len; i++) {
                    if (strictI(v, m, i)) {
                        int m2 = v[i] > m ? v[i] : m;
                        if (!strictI(v, m2, i + 1)) { ce3 = "v=" + Arrays.toString(v) + ", m=" + m + ", i=" + i; break search3; }
                    }
                }
            }
        }
        System.out.println("C3. maxArr, invariant v[k] < m instead of <=: not preserved by the body, e.g. at " + ce3);
        check("C3 counterexample found", ce3 != null);
    }

    static boolean strictI(int[] v, int m, int i) {
        if (!(1 <= i && i <= v.length)) return false;
        boolean all = true;
        for (int k = 0; k < i; k++) all &= v[k] < m;
        return all;
    }

    public static void main(String[] args) throws Exception {
        String path = args.length > 0 ? args[0]
                : (Files.exists(Paths.get("examples/hw6.funny")) ? "examples/hw6.funny" : "funny-hoare/examples/hw6.funny");
        String src = new String(Files.readAllBytes(Paths.get(path)), StandardCharsets.UTF_8);
        partA(src);
        partBsum();
        partBdivmod();
        partBmax();
        partC();
        System.out.println("total checks=" + total + ", failed=" + failed);
        if (failed > 0) System.exit(1);
    }
}

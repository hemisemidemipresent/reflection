// Fundamental sequences for the Degrees of Reflection OCF, C(a, b).
// Same rules as FundamentalSequences.lean; they are explained in FUNDAMENTAL_SEQUENCES.md.
//
// A term is one of
//   []         0
//   [a, b]     C(a, b);  C(0, b) is b + 1
//   [e, c, r]  T^e*c + r (only inside first arguments)
// Notations are the terms below C(T, 0), the first uncountable value.
const TOCF = (() => {
    // Equal terms are the same object, so === is equality and results can be cached.
    const table = new Map(), ids = new WeakMap();
    function make(...parts) {
        const key = parts.map(p => ids.get(p)).join();
        let t = table.get(key);
        if (!t) {
            t = Object.freeze(parts);
            table.set(key, t);
            ids.set(t, table.size);
        }
        return t;
    }
    // Accepts copies of terms, e.g. after JSON or structuredClone.
    const intern = t => ids.has(t) ? t : make(...t.map(intern));
    function cached(f) {
        const cache = new Map();
        return (...args) => {
            const key = args.map(x => ids.get(x)).join();
            let v = cache.get(key);
            if (v === undefined) cache.set(key, v = f(...args));
            return v;
        };
    }

    const zero = make();
    const C = (a, b) => make(a, b);
    const add = (e, c, r) => make(e, c, r);
    const isC = t => t.length == 2;
    const isAdd = t => t.length == 3;
    const succ = t => C(zero, t);
    const isSucc = t => isC(t) && t[0] === zero;
    const one = succ(zero);
    const T = add(one, one, zero);
    const Omega = C(T, zero);

    // ---- The order ----
    const lt = cached((x, y) => {
        if (x === y || y === zero) return false;
        if (x === zero) return true;
        if (x.length != y.length) return isC(x);
        if (isAdd(x)) {
            const i = x[0] !== y[0] ? 0 : x[1] !== y[1] ? 1 : 2;
            return lt(x[i], y[i]);
        }
        if (x[0] === y[0]) return lt(x[1], y[1]);
        if (lt(x[0], y[0])) return lt(x[1], y) && coherent(y, x[0]);
        return !(lt(y[1], x) && coherent(x, y[0]));
    });
    // x is in the hull H_s(k)
    const hull = cached((k, s, x) => {
        const ok = a => hull(k, s, a) && (!isC(a) || lt(a, s));
        if (x === zero) return true;
        if (isC(x)) return lt(x, k) || (ok(x[0]) && hull(k, s, x[1]));
        return ok(x[0]) && lt(x[1], s) && hull(k, s, x[1]) && ok(x[2]);
    });
    // each coefficient c of x is in H_c(k)
    const coherent = cached((k, x) => {
        if (x === zero) return true;
        if (isC(x)) return hull(k, x, x);
        return coherent(k, x[0]) && hull(k, x[1], x[1]) && coherent(k, x[2]);
    });
    const max = (x, y) => lt(x, y) ? y : x;

    // ---- Normal forms ----
    // b is the least second argument for the value C(a, b)
    const least = (a, b) => b === zero || a === zero ||
        (isC(b) && (b[0] === a || (lt(a, b[0]) && coherent(b, a))));
    const legal = cached(x => {
        if (!x.every(legal)) return false;
        if (x === zero) return true;
        if (isC(x)) return !isAdd(x[1]) && least(x[0], x[1]);
        const [e, c, r] = x;
        return e !== zero && c !== zero && !isAdd(c) && (!isAdd(r) || lt(r[0], e));
    });
    // the largest component of x below k
    const component = cached((k, x) => {
        if (x === zero) return zero;
        if (isSucc(x)) return component(k, x[1]);
        if (isC(x) && lt(x, k)) return x;
        return x.map(p => component(k, p)).reduce(max);
    });
    // the largest critical part of v = C(a, b): b, or a component of a below v
    const crit = v => max(v[1], max(component(v, v[0]), component(v, v[1])));
    // the least second argument for the value C(a, x)
    const fit = cached((a, x) => {
        if (least(a, x)) return x;
        const y = fit(a, x[1]);
        if (x[0] === zero || lt(x, C(a, y))) return y;
        return fit(a, crit(x));
    });
    const normal = (a, x) => C(a, fit(a, x));

    // ---- Fundamental sequences ----
    // T^e*c + r, where c or e can be 0
    const term = (e, c, r) => c === zero ? r : e === zero ? c : add(e, c, r);
    // How a != 0 is approximated:
    //   {pred}     a = pred + 1
    //   {f}        a[s] = f(s), s a coefficient below T
    //   {next, f}  a[x] = f(x), where x approximates the coefficient next
    function approximate(a) {
        const wrap = (p, g) =>
            p.pred ? { pred: g(p.pred) } : { next: p.next, f: x => g(p.f(x)) };
        if (isSucc(a)) return { pred: a[1] };
        if (isC(a)) return { next: a, f: x => x };
        const [e, c, r] = a;
        if (r !== zero) return wrap(approximate(r), x => add(e, c, x));
        if (!isSucc(c)) return { next: c, f: x => term(e, x, zero) };
        const p = approximate(e);
        if (p.pred) return { f: s => term(e, c[1], term(p.pred, s, zero)) };
        return wrap(p, x => term(e, c[1], term(x, one, zero)));
    }
    function sequence(v, n) {
        if (v === zero) return zero;
        if (isSucc(v)) return v[1];
        // the path of coefficients that have to change
        const path = [v], how = [approximate(v[0])];
        while (how.at(-1).next) {
            path.push(how.at(-1).next);
            how.push(approximate(path.at(-1)[0]));
        }
        const last = path.length - 1, t = path[last], { pred, f } = how[last];
        // path[to], with path[from] replaced by x
        const lift = (x, from, to) => {
            for (let i = from - 1; i >= to; i--) x = normal(how[i].f(x), crit(path[i]));
            return x;
        };
        if (pred) {
            let x = crit(t);
            for (let i = 0; i <= n; i++) x = normal(pred, x);
            return lift(x, last, 0);
        }
        const root = path.findLastIndex(r => lt(r, t));
        if (root < 0) throw new Error("uncountable cofinality");
        const bad = path[root];
        if (lt(crit(t), bad) && !lt(bad[0], f(path[root + 1]))) {
            // t collapses to the bad root: iterate the bad root
            let x = succ(crit(bad));
            for (let i = 0; i <= n; i++) x = lift(x, last, root);
            return lift(x, root, 0);
        }
        // copy the part after the bad root
        const step = s => normal(f(s), max(crit(t), crit(bad)));
        let s = one;
        for (let i = 0; i < n; i++) s = lift(step(s), last, root + 1);
        return lift(step(s), last, 0);
    }

    // ---- Strings ----
    function show(x) {
        let n = 0;
        while (isSucc(x)) { x = x[1]; n++; }
        if (x === zero) return String(n);
        if (isC(x)) return `C(${show(x[0])},${show(x[1])})` + (n ? "+" + n : "");
        const [e, c, r] = x;
        const atom = y => {
            const string = show(y);
            return y === T || /^\d+$/.test(string) || (isC(y) && !isSucc(y)) ? string : `(${string})`;
        };
        return "T" + (e === one ? "" : "^" + atom(e)) + (c === one ? "" : "*" + atom(c)) +
            (r === zero ? "" : "+" + show(r));
    }
    function parse(string) {
        const tokens = string.replace(/\s/g, "").replace(/·/g, "*").match(/\d+|[^\d]/g) ?? ["0"];
        let i = 0;
        const fail = message => { throw new Error(message + ": " + string); };
        const eat = c => tokens[i] === c && ++i > 0;
        const expect = c => { if (!eat(c)) fail(`expected "${c}"`); };
        const check = x => legal(x) ? x : fail("not a normal form");
        const number = (n, x) => { while (n-- > 0) x = succ(x); return x; };
        function atom() {
            if (/^\d+$/.test(tokens[i] ?? "")) return number(Number(tokens[i++]), zero);
            if (eat("(")) { const x = sum(); expect(")"); return x; }
            if (eat("T")) return check(term(eat("^") ? atom() : one, one, zero));
            expect("C"); expect("(");
            const a = sum(); expect(",");
            const b = sum(); expect(")");
            if (isAdd(b)) fail("the second argument has to be below T");
            return normal(a, b);
        }
        function sum() {
            let x;
            if (eat("T")) {
                const e = eat("^") ? atom() : one, c = eat("*") ? atom() : one;
                return check(term(e, c, eat("+") ? sum() : zero));
            }
            x = atom();
            while (eat("+")) {
                if (isAdd(x) || !/^\d+$/.test(tokens[i] ?? "")) fail("only numbers can be added to a value");
                x = number(Number(tokens[i++]), x);
            }
            return x;
        }
        const x = sum();
        if (i < tokens.length) fail("unexpected " + tokens[i]);
        if (!lt(x, Omega)) fail("not countable");
        return x;
    }

    // C(C(T^^n, 0), 0), where T^^0 = 1
    function limit(n) {
        let x = one;
        for (let i = 0; i < n; i++) x = add(x, one, zero);
        return C(C(x, zero), zero);
    }
    return { intern, lt, legal, zero, isSucc, sequence, show, parse, limit };
})();

function lessOrEqual(a, b) {
    return !TOCF.lt(TOCF.intern(b), TOCF.intern(a));
}

function expandLimit(n) {
    return TOCF.limit(n);
}

// For a successor this is the predecessor.
function expand(a, n) {
    return TOCF.sequence(TOCF.intern(a), n);
}

// As in the template, this is also true for 0.
function isSuccessor(a) {
    const x = TOCF.intern(a);
    return x === TOCF.zero || TOCF.isSucc(x);
}

function notationToString(a) {
    return TOCF.show(TOCF.intern(a));
}

// Second arguments are made least, e.g. "C(1,1)" gives C(1,0).
function notationFromString(s) {
    return TOCF.parse(s);
}

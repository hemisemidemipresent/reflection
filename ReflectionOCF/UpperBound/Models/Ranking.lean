import ReflectionOCF.UpperBound.Models.Reflection

/-!
# `L_Ω` contains `V_ω` and a ranking of every provably well-founded relation

Work in a structure `(M, E, c)` of `UpperBound.Models.Axioms`. `hf`: some element of `c` is `V_ω` in the sense of `M`. `ranking`: if `TI(≺)` holds
in `M`, then `c` contains a set `g` of pairs `(x, v)` such that `(x, v) ∈ g` and `y ≺ x` imply `(y, v') ∈ g` for some
`v' ∈ v`, with every `x ∈ V_ω` occurring. So `rank v` bounds the `≺`-rank of `x`. The statement `thR` is bounded.
-/
namespace ROCF
open G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- `inner`, for structures in any universe. -/
def inn {M : Type*} (E : M → M → Prop) (a : M) : {y // E y a} → {y // E y a} → Prop := fun x y => E x.1 y.1

namespace G
/-- `φ` relativized to the last variable. -/
def rla : {n : ℕ} → Fml n → G (n + 1)
  | _, .mem i j => mem i.castSucc j.castSucc
  | _, .eq i j => eq i.castSucc j.castSucc
  | _, .neg φ => neg (rla φ)
  | _, .and φ ψ => and (rla φ) (rla ψ)
  | n, .all φ => ball (Fin.last n) (rla φ)
theorem d0_rla : ∀ {n : ℕ} (φ : Fml n), (rla φ).D0
  | _, .mem i j => trivial
  | _, .eq i j => d0_eq _ _
  | _, .neg φ => d0_rla φ
  | _, .and φ ψ => ⟨d0_rla φ, d0_rla ψ⟩
  | _, .all φ => d0_rla φ
theorem s_rla {M : Type*} {E : M → M → Prop} (h : Ex E) {a : M} : ∀ {n : ℕ} (φ : Fml n) (e : Fin n → {y // E y a}),
    SatG E (rla φ) (Fin.snoc (fun i => (e i).1) a : Fin (n + 1) → M) ↔ Fml.Sat (inn E a) φ e
  | _, .mem i j, e => by simp only [rla, sat_mem, Fin.snoc_castSucc]; exact Iff.rfl
  | _, .eq i j, e => by simp only [rla, s_eq h, Fin.snoc_castSucc]; exact Subtype.ext_iff.symm
  | _, .neg φ, e => not_congr (s_rla h φ e)
  | _, .and φ ψ, e => and_congr (s_rla h φ e) (s_rla h ψ e)
  | n, .all φ, e => by
    have hc : ∀ x : {y // E y a}, (Fin.cons x.1 (Fin.snoc (fun i => (e i).1) a : Fin (n + 1) → M) : Fin (n + 2) → M) =
        Fin.snoc (fun i => ((Fin.cons x e : Fin (n + 1) → {y // E y a}) i).1) a := by
      intro x
      rw [Fin.cons_snoc_eq_snoc_cons]; congr 1; funext i
      exact Fin.cases rfl (fun i => rfl) i
    simp only [rla, sat_ball, Fin.snoc_last]
    exact ⟨fun h1 x => (s_rla h φ _).1 (hc x ▸ h1 x.1 x.2), fun h1 x hx => by
      have := (s_rla h φ _).2 (h1 ⟨x, hx⟩); rwa [← hc] at this⟩

/-- `(v_x, v_v) ∈ v_g` -/
def inG {n : ℕ} (g x v : Fin n) : G n := bex g (prG 0 x.succ v.succ)
/-- `∃ v (v_x, v) ∈ v_g` -/
def exV {n : ℕ} (g x : Fin n) : G n := bex g (bex 0 (bex 0 (prG 2 x.succ.succ.succ 0)))
/-- variables `(g, a)` -/
def goodG (φ : Fml 2) : G 2 := ball 0 (ball 0 (ball 0 (ball 1 (imp (prG 3 1 0)
  (ball 5 (imp ((rla φ).ren ![0, 2, 6]) (bex 1 (inG 6 1 0))))))))
/-- variable `g` -/
def stgG : G 1 := ball 0 (ball 0 (ball 0 (ball 1 (imp (prG 3 1 0) (or (ball 0 ff)
  (bex 1 (bex 2 (bex 6 (bex 0 (bex 0 (bex 9 (bex 0 (bex 0 (and (prG 5 7 3) (and (prG 2 6 0)
    (and (ball 8 (or (mem 0 4) (eq 0 1))) (and (ball 3 (mem 0 9)) (mem 0 8))))))))))))))))))
end G

section Sem
variable {M : Type*} (E : M → M → Prop)
def InP (g x v : M) : Prop := ∃ p, E p g ∧ Pr E p x v
def Good (R : M → M → Prop) (a g : M) : Prop :=
  ∀ p, E p g → ∀ x v, Pr E p x v → ∀ y, E y a → R y x → ∃ v', E v' v ∧ InP E g y v'
def Stg (g : M) : Prop := ∀ p, E p g → ∀ n x, Pr E p n x → (∀ u, ¬ E u x) ∨
  ∃ m1 m2 y z, E m1 n ∧ E m2 n ∧ InP E g m1 y ∧ InP E g m2 z ∧ ∀ u, E u x ↔ E u y ∨ u = z
/-- `y ≺ x`, relativized to `a` -/
def Rl (φ : Fml 2) (a y x : M) : Prop := SatG E (rla φ) ![y, x, a]
variable {E} (h : Ex E) {n : ℕ} {e : Fin n → M}
include h
theorem s_in {g x v : Fin n} : SatG E (inG g x v) e ↔ InP E (e g) (e x) (e v) := by
  simp only [inG, sat_bex, s_pr h, Fin.cons_zero, Fin.cons_succ]; exact Iff.rfl
theorem s_exV {g x : Fin n} : SatG E (exV g x) e ↔ ∃ v, InP E (e g) (e x) v := by
  simp only [exV, sat_bex, s_pr h]
  constructor
  · rintro ⟨p, hp, s, hs, v, hv, h1⟩; exact ⟨v, p, hp, h1⟩
  · rintro ⟨v, p, hp, h1⟩
    obtain ⟨t, ht, _, h3⟩ := h1.mem
    exact ⟨p, hp, t, ht, v, h3, h1⟩
theorem s_good {φ : Fml 2} {g a : Fin n} : SatG E ((goodG φ).ren ![g, a]) e ↔ Good E (Rl E φ (e a)) (e a) (e g) := by
  rw [sat_ren]
  simp only [goodG, sat_ball, sat_imp, s_pr h, sat_bex, sat_ren, s_in h]
  have hR : ∀ (y v x s p : M) , ((Fin.cons y (Fin.cons v (Fin.cons x (Fin.cons s (Fin.cons p (e ∘ ![g, a]) : Fin 3 → M) : Fin 4 → M) : Fin 5 → M) : Fin 6 → M) : Fin 7 → M) ∘
      ![0, 2, 6]) = ![y, x, e a] := by
    intro y v x s p; funext i
    refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i) i
  simp only [hR]
  constructor
  · intro h1 p hp x v hpr y hy hR
    obtain ⟨t, ht, h2, h3⟩ := hpr.mem
    exact h1 p hp t ht x h2 v h3 hpr y hy hR
  · intro h1 p hp s hs x hx v hv hpr y hy hR
    exact h1 p hp x v hpr y hy hR
theorem s_stg {g : Fin n} : SatG E (stgG.ren fun _ => g) e ↔ Stg E (e g) := by
  rw [sat_ren]
  simp only [stgG, sat_ball, sat_imp, s_pr h, sat_bex, sat_and, sat_or, s_eq h, sat_mem, ff, sat_neg, and_not_self]
  constructor
  · intro h1 p hp n x hpr
    obtain ⟨t, ht, h2, h3⟩ := hpr.mem
    rcases h1 p hp t ht n h2 x h3 hpr with h4 | ⟨m1, hm1, m2, hm2, p1, hp1, s1, _, y, _, p2, hp2, s2, _, z, _, h5, h6, h7, h8, h9⟩
    · exact Or.inl h4
    · refine Or.inr ⟨m1, m2, y, z, hm1, hm2, ⟨p1, hp1, h5⟩, ⟨p2, hp2, h6⟩, fun u => ⟨h7 u, ?_⟩⟩
      rintro (h10 | rfl); exacts [h8 u h10, h9]
  · intro h1 p hp s hs n hn x hx hpr
    rcases h1 p hp n x hpr with h4 | ⟨m1, m2, y, z, hm1, hm2, ⟨p1, hp1, h5⟩, ⟨p2, hp2, h6⟩, h7⟩
    · exact Or.inl h4
    · obtain ⟨t1, ht1, _, hy⟩ := h5.mem
      obtain ⟨t2, ht2, _, hz⟩ := h6.mem
      exact Or.inr ⟨m1, hm1, m2, hm2, p1, hp1, t1, ht1, y, hy, p2, hp2, t2, ht2, z, hz, h5, h6, fun u => (h7 u).1,
        fun u hu => (h7 u).2 (Or.inl hu), (h7 z).2 (Or.inr rfl)⟩
end Sem

theorem d0_good (φ : Fml 2) : (goodG φ).D0 := ⟨d0_pr _ _ _, d0_ren _ _ (d0_rla φ), d0_pr _ _ _⟩
theorem d0_exV {n : ℕ} (g x : Fin n) : (exV g x).D0 := d0_pr _ _ _
theorem d0_inG {n : ℕ} (g x v : Fin n) : (inG g x v).D0 := d0_pr _ _ _
theorem d0_stg : stgG.D0 := ⟨d0_pr _ _ _, ⟨trivial, trivial⟩, d0_pr _ _ _, d0_pr _ _ _, ⟨trivial, d0_eq _ _⟩, trivial, trivial⟩

/-- `V_ω`-like sets: `∅ ∈ a`, `x ∪ {y} ∈ a`, `a` transitive. -/
structure HFc {M : Type*} (E : M → M → Prop) (a : M) : Prop where
  em : ∃ x, E x a ∧ ∀ y, ¬ E y x
  adj : ∀ x, E x a → ∀ y, E y a → ∃ w, E w a ∧ ∀ u, E u w ↔ E u x ∨ u = y
  tr : ∀ x, E x a → ∀ u, E u x → E u a

/-- Every element of `a` has a construction in `z`. -/
def Cst {M : Type*} (E : M → M → Prop) (a z : M) : Prop := ∀ x, E x a → ∃ h, E h z ∧ ∃ n, E n z ∧ Stg E h ∧ InP E h n x

/-- The bounded statement: `x` contains some `a` as above, a ranking of `≺` on `a`, and a set with constructions for the elements of `a`. -/
def thR (φ : Fml 2) : G 1 := bex 0 (bex 1 (bex 2 (and (bex 2 (ball 0 ff)) (and
  (ball 2 (ball 3 (bex 4 (and (ball 0 (or (mem 0 3) (eq 0 2))) (and (ball 2 (mem 0 1)) (mem 1 0)))))) (and
  (ball 2 (ball 0 (mem 0 4))) (and ((goodG φ).ren ![1, 2]) (and (ball 2 (exV 2 0))
  (ball 2 (bex 1 (bex 2 (and (stgG.ren fun _ => 1) (inG 1 0 2))))))))))))
theorem d0_thR (φ : Fml 2) : (thR φ).D0 :=
  ⟨⟨trivial, trivial⟩, ⟨⟨trivial, d0_eq _ _⟩, trivial, trivial⟩, trivial, d0_ren _ _ (d0_good φ), d0_exV _ _, d0_ren _ _ d0_stg, d0_inG _ _ _⟩
theorem s_thR {M : Type*} {E : M → M → Prop} (h : Ex E) {φ : Fml 2} {e : Fin 1 → M} : SatG E (thR φ) e ↔
    ∃ a, E a (e 0) ∧ ∃ g, E g (e 0) ∧ ∃ z, E z (e 0) ∧ HFc E a ∧ Good E (Rl E φ a) a g ∧ (∀ x, E x a → ∃ v, InP E g x v) ∧ Cst E a z := by
  simp only [thR, sat_bex, sat_and, sat_ball, s_good h, s_exV h, sat_or, s_eq h, sat_mem, ff, sat_neg, and_not_self, s_stg h, s_in h]
  refine exists_congr fun a => and_congr Iff.rfl (exists_congr fun g => and_congr Iff.rfl (exists_congr fun z => and_congr Iff.rfl ?_))
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨h1, fun x hx y hy => ?_, h3⟩, h4, h5, h6⟩
    obtain ⟨w, hw, h6, h7, h8⟩ := h2 x hx y hy
    exact ⟨w, hw, fun u => ⟨h6 u, by rintro (h9 | rfl); exacts [h7 u h9, h8]⟩⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    refine ⟨h1, fun x hx y hy => ?_, h3, h4, h5, h6⟩
    obtain ⟨w, hw, h6⟩ := h2 x hx y hy
    exact ⟨w, hw, fun u => (h6 u).1, fun u hu => (h6 u).2 (Or.inl hu), (h6 y).2 (Or.inr rfl)⟩

theorem Ch.adj {M : Type*} {E : M → M → Prop} {z x y : M} (h : Ch E z) (hx : E x z) (hy : E y z) :
    ∃ w, E w z ∧ ∀ u, E u w ↔ E u x ∨ u = y := by
  obtain ⟨s, hs, h1⟩ := h.pr y hy y hy
  obtain ⟨w, hw, h2⟩ := h.un2 x hx s hs
  refine ⟨w, hw, fun u => (h2 u).trans (or_congr Iff.rfl ((h1 u).trans (or_self_iff)))⟩

namespace KPc
variable {M : Type} {E : M → M → Prop} {c : M} (H : KPc M E c)
include H

/-- **`V_ω` exists in `c`.** -/
theorem hf : ∃ a, E a c ∧ IsHF E a ∧ HFc E a ∧ ∃ z, E z c ∧ Cst E a z := by
  have hE : Ex E := H.ext
  obtain ⟨z, hzc, hz⟩ := H.Om
  -- the sets with a construction in `z`
  obtain ⟨A, hAc, hA⟩ := H.Sepc (k := 0) (.bex 1 (.bex 2 (.and (stgG.ren fun _ => 1) (inG 1 0 2)))) ⟨d0_ren _ _ d0_stg, d0_inG _ _ _⟩ z
    Fin.elim0 hzc (fun i => i.elim0)
  have hA : ∀ x, E x A ↔ E x z ∧ ∃ g, E g z ∧ ∃ n, E n z ∧ Stg E g ∧ InP E g n x := fun x => by
    rw [hA x]
    simp only [sat_bex, sat_and, s_stg hE, s_in hE]; exact Iff.rfl
  -- induction along the first components
  have ind : ∀ {g : M}, Stg E g → ∀ (P : M → Prop), (∀ x, (∀ u, ¬ E u x) → P x) →
      (∀ x y w, P y → P w → (∀ u, E u x ↔ E u y ∨ u = w) → P x) →
      (∃ (k : ℕ) (φ : G (k + 1)) (v : Fin k → M), ∀ n, SatG E φ (Fin.cons n v) ↔ ∀ x, InP E g n x → P x) → ∀ n x, InP E g n x → P x := by
    rintro g hg P h0 h1 ⟨k, φ, v, hφ⟩ n
    rw [← hφ]
    refine H.found φ v (fun n ih => (hφ n).2 ?_) n
    rintro x ⟨p, hp, hpr⟩
    rcases hg p hp n x hpr with h2 | ⟨m1, m2, y, w, hm1, hm2, h3, h4, h5⟩
    · exact h0 x h2
    · exact h1 x y w ((hφ m1).1 (ih m1 hm1) y h3) ((hφ m2).1 (ih m2 hm2) w h4) h5
  have def1 : ∀ (g b : M), ∃ (k : ℕ) (φ : G (k + 1)) (v : Fin k → M), ∀ n, SatG E φ (Fin.cons n v) ↔ ∀ x, InP E g n x → E x b := by
    intro g b
    refine ⟨2, .ball 1 (.ball 0 (.ball 0 (.imp (prG 2 3 0) (.mem 0 5)))), ![g, b], fun n => ?_⟩
    simp only [sat_ball, sat_imp, s_pr hE, sat_mem]
    constructor
    · rintro h x ⟨p, hp, hpr⟩
      obtain ⟨t, ht, _, h3⟩ := hpr.mem
      exact h p hp t ht x h3 hpr
    · intro h p hp s hs x hx hpr
      exact h x ⟨p, hp, hpr⟩
  have def2 : ∀ (g b : M), ∃ (k : ℕ) (φ : G (k + 1)) (v : Fin k → M), ∀ n, SatG E φ (Fin.cons n v) ↔
      ∀ x, InP E g n x → (E x b ∧ ∀ u, E u x → E u b) := by
    intro g b
    refine ⟨2, .ball 1 (.ball 0 (.ball 0 (.imp (prG 2 3 0) (.and (.mem 0 5) (.ball 0 (.mem 0 6)))))), ![g, b], fun n => ?_⟩
    simp only [sat_ball, sat_imp, s_pr hE, sat_mem, sat_and]
    constructor
    · rintro h x ⟨p, hp, hpr⟩
      obtain ⟨t, ht, _, h3⟩ := hpr.mem
      exact h p hp t ht x h3 hpr
    · intro h p hp s hs x hx hpr
      exact h x ⟨p, hp, hpr⟩
  have em : ∃ x, E x A ∧ ∀ y, ¬ E y x := by
    obtain ⟨o, ho, hoe⟩ := hz.em
    obtain ⟨p, hp, hpr⟩ := hz.pair ho ho
    obtain ⟨g, hg, hgp⟩ := hz.pr p hp p hp
    refine ⟨o, (hA o).2 ⟨ho, g, hg, o, ho, fun q hq n x hqr => ?_, p, (hgp p).2 (Or.inl rfl), hpr⟩, hoe⟩
    obtain rfl : q = p := by simpa using (hgp q).1 hq
    obtain ⟨rfl, rfl⟩ := hpr.inj hqr
    exact Or.inl hoe
  have adj : ∀ x, E x A → ∀ y, E y A → ∃ w, E w A ∧ ∀ u, E u w ↔ E u x ∨ u = y := by
    intro x hx y hy
    obtain ⟨hxz, g, hg, n, hn, hsg, hi⟩ := (hA x).1 hx
    obtain ⟨hyz, g', hg', n', hn', hsg', hi'⟩ := (hA y).1 hy
    obtain ⟨w, hw, hwu⟩ := hz.adj hxz hyz
    obtain ⟨N, hN, hNu⟩ := hz.pr n hn n' hn'
    obtain ⟨q, hq, hqr⟩ := hz.pair hN hw
    obtain ⟨g1, hg1, hg1u⟩ := hz.un2 g hg g' hg'
    obtain ⟨g2, hg2, hg2u⟩ := hz.adj hg1 hq
    have m1 : ∀ {a b}, InP E g a b → InP E g2 a b := fun ⟨p, hp, h⟩ => ⟨p, (hg2u p).2 (Or.inl ((hg1u p).2 (Or.inl hp))), h⟩
    have m2 : ∀ {a b}, InP E g' a b → InP E g2 a b := fun ⟨p, hp, h⟩ => ⟨p, (hg2u p).2 (Or.inl ((hg1u p).2 (Or.inr hp))), h⟩
    refine ⟨w, (hA w).2 ⟨hw, g2, hg2, N, hN, fun p hp a b hpr => ?_, q, (hg2u q).2 (Or.inr rfl), hqr⟩, hwu⟩
    rcases (hg2u p).1 hp with hp | rfl
    · rcases (hg1u p).1 hp with hp | hp
      · rcases hsg p hp a b hpr with h1 | ⟨k1, k2, y1, y2, h2, h3, h4, h5, h6⟩
        · exact Or.inl h1
        · exact Or.inr ⟨k1, k2, y1, y2, h2, h3, m1 h4, m1 h5, h6⟩
      · rcases hsg' p hp a b hpr with h1 | ⟨k1, k2, y1, y2, h2, h3, h4, h5, h6⟩
        · exact Or.inl h1
        · exact Or.inr ⟨k1, k2, y1, y2, h2, h3, m2 h4, m2 h5, h6⟩
    · obtain ⟨rfl, rfl⟩ := hqr.inj hpr
      exact Or.inr ⟨n, n', x, y, (hNu n).2 (Or.inl rfl), (hNu n').2 (Or.inr rfl), m1 hi, m2 hi', hwu⟩
  have tr : ∀ x, E x A → ∀ u, E u x → E u A := by
    intro x hx
    obtain ⟨hxz, g, hg, n, hn, hsg, hi⟩ := (hA x).1 hx
    refine (ind hsg (fun x => E x A ∧ ∀ u, E u x → E u A) (fun x h0 => ?_) (fun x y w hy hw hu => ?_) (def2 g A) n x hi).2
    · obtain ⟨o, ho, h1⟩ := em
      refine ⟨?_, fun u hu => absurd hu (h0 u)⟩
      rwa [hE x o fun u => ⟨fun h => absurd h (h0 u), fun h => absurd h (h1 u)⟩]
    · obtain ⟨o, ho, h1⟩ := adj y hy.1 w hw.1
      refine ⟨by rwa [hE x o fun u => (hu u).trans (h1 u).symm], fun u hux => ?_⟩
      rcases (hu u).1 hux with h2 | rfl
      exacts [hy.2 u h2, hw.1]
  refine ⟨A, hAc, ⟨⟨em, fun x y hx hy => adj x hx y hy⟩, fun b hb x hx => ?_⟩, ⟨em, adj, tr⟩, z, hzc, fun x hx => ((hA x).1 hx).2⟩
  obtain ⟨_, g, _, n, _, hsg, hi⟩ := (hA x).1 hx
  refine ind hsg (fun x => E x b) (fun x h0 => ?_) (fun x y w hy hw hu => ?_) (def1 g b) n x hi
  · obtain ⟨o, ho, h1⟩ := hb.1
    rwa [hE x o fun u => ⟨fun h => absurd h (h0 u), fun h => absurd h (h1 u)⟩]
  · obtain ⟨o, ho, h1⟩ := hb.2 y w hy hw
    rwa [hE x o fun u => (hu u).trans (h1 u).symm]
end KPc
end ROCF

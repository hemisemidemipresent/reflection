import Mathlib.Tactic.FinCases
import Mathlib.Data.Finite.Prod
import ReflectionOCF.LowerBound.Definability.HereditarilyFinite
import ReflectionOCF.LowerBound.Terms.Terms

/-!
# Definability of relations on terms over the hereditarily finite sets

`Dc k R`: the relation `R` on terms is defined over `V_ω` by a first-order formula (on codes). `Dr k R`: the same with a hereditarily finite set as a parameter.
`rec3`: relations defined by recursion on subterms; `ind3`: inductively defined relations.
-/
noncomputable section
namespace ROCF.Nt
open Lb Fml Set
set_option linter.unusedVariables false

/-! ## Definability over `Hf` -/
def Uh (k : ℕ) (R : (Fin k → Hf) → Prop) : Prop := ∃ φ : Fml k, ∀ v : Fin k → Hf, Sat Ef φ v ↔ R v
section
variable {k m : ℕ} {R S : (Fin k → Hf) → Prop}
theorem Uh.of {R : ∀ N : Type, (N → N → Prop) → (Fin k → N) → Prop} (h : Un k R) : Uh k (R Hf Ef) := by obtain ⟨φ, h⟩ := h; exact ⟨φ, h Hf Ef⟩
theorem Uh.cg (h : ∀ v, R v ↔ S v) (hR : Uh k R) : Uh k S := by obtain ⟨φ, h1⟩ := hR; exact ⟨φ, fun v => (h1 v).trans (h v)⟩
theorem Uh.mem (i j : Fin k) : Uh k fun v => Ef (v i) (v j) := ⟨.mem i j, fun _ => Iff.rfl⟩
theorem Uh.eq (i j : Fin k) : Uh k fun v => v i = v j := ⟨.eq i j, fun _ => Iff.rfl⟩
theorem Uh.not (h : Uh k R) : Uh k fun v => ¬ R v := by obtain ⟨φ, h⟩ := h; exact ⟨.neg φ, fun v => not_congr (h v)⟩
theorem Uh.and (h : Uh k R) (h' : Uh k S) : Uh k fun v => R v ∧ S v := by
  obtain ⟨φ, h⟩ := h; obtain ⟨ψ, h'⟩ := h'; exact ⟨.and φ ψ, fun v => and_congr (h v) (h' v)⟩
theorem Uh.imp (h : Uh k R) (h' : Uh k S) : Uh k fun v => R v → S v := (h.and h'.not).not.cg fun v => by tauto
theorem Uh.all {R : (Fin k → Hf) → Hf → Prop} (h : Uh (k + 1) fun v => R (Fin.tail v) (v 0)) : Uh k fun v => ∀ x, R v x := by
  obtain ⟨φ, h⟩ := h
  exact ⟨.all φ, fun v => forall_congr' fun x => (h _).trans (Iff.of_eq (by simp only [Fin.tail_cons, Fin.cons_zero]))⟩
theorem Uh.ex {R : (Fin k → Hf) → Hf → Prop} (h : Uh (k + 1) fun v => R (Fin.tail v) (v 0)) : Uh k fun v => ∃ x, R v x :=
  (Uh.all (R := fun v x => ¬ R v x) h.not).not.cg fun v => by simp
theorem Uh.sb (h : Uh k R) (f : Fin k → Fin m) : Uh m fun v => R (v ∘ f) := by
  obtain ⟨φ, h⟩ := h; exact ⟨φ.ren f, fun v => (Fml.sat_ren f φ v).trans (h _)⟩
end

/-! ## Codes of terms -/
def tg : ℕ → BT
  | 0 => .lf
  | n + 1 => .nd .lf (tg n)
def tgP {K : ℕ} : ℕ → Pat K
  | 0 => .lf
  | n + 1 => .nd .lf (tgP n)
theorem tgP_sub {K : ℕ} (σ : Fin K → BT) : ∀ n, (tgP n).sub σ = tg n
  | 0 => rfl
  | n + 1 => by rw [tgP, Pat.sub, tgP_sub, tg]; rfl
theorem tg_inj : ∀ {m n : ℕ}, tg m = tg n → m = n
  | 0, 0, _ => rfl
  | m + 1, n + 1, h => by rw [tg, tg] at h; injection h with _ h; rw [tg_inj h]
  | 0, n + 1, h => by cases h
  | m + 1, 0, h => by cases h
open Tt
def cT : Tt → BT
  | oo => .nd (tg 0) .lf
  | kk => .nd (tg 1) .lf
  | w x => .nd (tg 2) (cT x)
  | nx x => .nd (tg 3) (cT x)
  | cons p r => .nd (tg 4) (.nd (cT p) (cT r))
  | ps π d s => .nd (tg 5) (.nd (cT π) (.nd (cT d) (cT s)))
theorem cT_inj : ∀ {x y : Tt}, cT x = cT y → x = y := by
  intro x
  induction x with
  | oo => intro y h; cases y <;> first | rfl | (simp only [cT] at h; injection h with h1 h2; exact absurd (tg_inj h1) (by decide))
  | kk => intro y h; cases y <;> first | rfl | (simp only [cT] at h; injection h with h1 h2; exact absurd (tg_inj h1) (by decide))
  | w x ih => intro y h; cases y <;> simp only [cT] at h <;> injection h with h1 h2 <;> first | exact absurd (tg_inj h1) (by decide) | rw [ih h2]
  | nx x ih => intro y h; cases y <;> simp only [cT] at h <;> injection h with h1 h2 <;> first | exact absurd (tg_inj h1) (by decide) | rw [ih h2]
  | cons p r i1 i2 =>
    intro y h; cases y <;> simp only [cT] at h <;> injection h with h1 h2 <;> first | (injection h2 with h2 h3; rw [i1 h2, i2 h3]) | exact absurd (tg_inj h1) (by decide)
  | ps π d s i1 i2 i3 =>
    intro y h; cases y <;> simp only [cT] at h <;> injection h with h1 h2 <;> first | (injection h2 with h2 h3; injection h3 with h3 h4; rw [i1 h2, i2 h3, i3 h4]) | exact absurd (tg_inj h1) (by decide)
def cH (t : Tt) : Hf := cB (cT t)
theorem cH_inj {x y : Tt} (h : cH x = cH y) : x = y := cT_inj (cB_inj h)
/-- The program for codes of terms. -/
def pgT : List (Cla 3) := [⟨.nd (tgP 0) .lf, []⟩, ⟨.nd (tgP 1) .lf, []⟩, ⟨.nd (tgP 2) (.v 0), [.v 0]⟩, ⟨.nd (tgP 3) (.v 0), [.v 0]⟩,
  ⟨.nd (tgP 4) (.nd (.v 0) (.v 1)), [.v 0, .v 1]⟩, ⟨.nd (tgP 5) (.nd (.v 0) (.nd (.v 1) (.v 2))), [.v 0, .v 1, .v 2]⟩]
theorem der_T {b : BT} : Der pgT b ↔ ∃ t, b = cT t := by
  constructor
  · intro h
    induction h with
    | mk c hc σ _ ih =>
      simp only [pgT, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨oo, by simp only [Pat.sub, tgP_sub, cT]⟩
      · exact ⟨kk, by simp only [Pat.sub, tgP_sub, cT]⟩
      · obtain ⟨x, hx⟩ := ih (.v 0) (by simp); exact ⟨w x, by simp only [Pat.sub, tgP_sub, cT] at hx ⊢; rw [hx]⟩
      · obtain ⟨x, hx⟩ := ih (.v 0) (by simp); exact ⟨nx x, by simp only [Pat.sub, tgP_sub, cT] at hx ⊢; rw [hx]⟩
      · obtain ⟨x, hx⟩ := ih (.v 0) (by simp); obtain ⟨y, hy⟩ := ih (.v 1) (by simp); exact ⟨cons x y, by simp only [Pat.sub, tgP_sub, cT] at hx hy ⊢; rw [hx, hy]⟩
      · obtain ⟨x, hx⟩ := ih (.v 0) (by simp); obtain ⟨y, hy⟩ := ih (.v 1) (by simp); obtain ⟨z, hz⟩ := ih (.v 2) (by simp)
        exact ⟨ps x y z, by simp only [Pat.sub, tgP_sub, cT] at hx hy hz ⊢; rw [hx, hy, hz]⟩
  · rintro ⟨t, rfl⟩
    induction t with
    | oo => have := Der.mk (P := pgT) ⟨.nd (tgP 0) .lf, []⟩ (by simp [pgT]) (fun _ => .lf) (by simp); simpa only [Pat.sub, tgP_sub] using this
    | kk => have := Der.mk (P := pgT) ⟨.nd (tgP 1) .lf, []⟩ (by simp [pgT]) (fun _ => .lf) (by simp); simpa only [Pat.sub, tgP_sub] using this
    | w x ih => have := Der.mk (P := pgT) ⟨.nd (tgP 2) (.v 0), [.v 0]⟩ (by simp [pgT]) (fun _ => cT x) (by simpa [Pat.sub] using ih); simpa only [Pat.sub, tgP_sub] using this
    | nx x ih => have := Der.mk (P := pgT) ⟨.nd (tgP 3) (.v 0), [.v 0]⟩ (by simp [pgT]) (fun _ => cT x) (by simpa [Pat.sub] using ih); simpa only [Pat.sub, tgP_sub] using this
    | cons p r i1 i2 =>
      have := Der.mk (P := pgT) ⟨.nd (tgP 4) (.nd (.v 0) (.v 1)), [.v 0, .v 1]⟩ (by simp [pgT]) ![cT p, cT r, .lf] (by simpa [Pat.sub] using ⟨i1, i2⟩)
      simpa only [Pat.sub, tgP_sub] using this
    | ps π d s i1 i2 i3 =>
      have := Der.mk (P := pgT) ⟨.nd (tgP 5) (.nd (.v 0) (.nd (.v 1) (.v 2))), [.v 0, .v 1, .v 2]⟩ (by simp [pgT]) ![cT π, cT d, cT s] (by simpa [Pat.sub] using ⟨i1, i2, i3⟩)
      simpa only [Pat.sub, tgP_sub] using this
def IsT (x : Hf) : Prop := ∃ t, x = cH t
theorem uh_T {k : ℕ} (i : Fin k) : Uh k fun v => IsT (v i) := by
  refine Uh.cg (fun v => ?_) ((Uh.of (un_rel pgT (.v 0 : Pat 1))).sb fun _ => i)
  rw [rel_iff]
  constructor
  · rintro ⟨σ, h1, h2⟩
    obtain ⟨t, ht⟩ := der_T.1 h2
    exact ⟨t, (congrFun h1 0).trans (congrArg cB ht)⟩
  · rintro ⟨t, ht⟩
    exact ⟨fun _ => cT t, funext fun _ => ht, der_T.2 ⟨t, rfl⟩⟩

/-! ## Relations on terms -/
/-- `R` is definable on codes, with a parameter. -/
def Dr (k : ℕ) (R : Hf → (Fin k → Tt) → Prop) : Prop := ∃ Q, Uh (k + 1) Q ∧ ∀ s (σ : Fin k → Tt), Q (Fin.cons s fun i => cH (σ i)) ↔ R s σ
abbrev Dc (k : ℕ) (R : (Fin k → Tt) → Prop) : Prop := Dr k fun _ => R
section
variable {k m : ℕ} {R S : Hf → (Fin k → Tt) → Prop}
theorem Dr.cg (h : ∀ s v, R s v ↔ S s v) (hR : Dr k R) : Dr k S := by obtain ⟨Q, h1, h2⟩ := hR; exact ⟨Q, h1, fun s v => (h2 s v).trans (h s v)⟩
theorem Dr.eq (i j : Fin k) : Dr k fun _ v => v i = v j := ⟨_, Uh.eq i.succ j.succ, fun s v => ⟨fun h => cH_inj h, fun h => congrArg cH h⟩⟩
theorem Dr.inS (i : Fin k) : Dr k fun s v => Ef (cH (v i)) s := ⟨_, Uh.mem i.succ 0, fun s v => Iff.rfl⟩
theorem Dr.not (h : Dr k R) : Dr k fun s v => ¬ R s v := by obtain ⟨Q, h1, h2⟩ := h; exact ⟨_, h1.not, fun s v => not_congr (h2 s v)⟩
theorem Dr.and (h : Dr k R) (h' : Dr k S) : Dr k fun s v => R s v ∧ S s v := by
  obtain ⟨Q, h1, h2⟩ := h; obtain ⟨Q', h1', h2'⟩ := h'; exact ⟨_, h1.and h1', fun s v => and_congr (h2 s v) (h2' s v)⟩
theorem Dr.or (h : Dr k R) (h' : Dr k S) : Dr k fun s v => R s v ∨ S s v := (h.not.and h'.not).not.cg fun s v => by tauto
theorem Dr.imp (h : Dr k R) (h' : Dr k S) : Dr k fun s v => R s v → S s v := (h.and h'.not).not.cg fun s v => by tauto
theorem Dr.iff (h : Dr k R) (h' : Dr k S) : Dr k fun s v => (R s v ↔ S s v) := ((h.imp h').and (h'.imp h)).cg fun s v => by tauto
theorem Dr.all {R : Hf → (Fin k → Tt) → Tt → Prop} (h : Dr (k + 1) fun s v => R s (Fin.tail v) (v 0)) : Dr k fun s v => ∀ x, R s v x := by
  obtain ⟨Q, h1, h2⟩ := h
  refine ⟨fun v => ∀ x, IsT x → Q (Fin.cons (v 0) (Fin.cons x (Fin.tail v))), Uh.all (R := fun v x => IsT x → Q (Fin.cons (v 0) (Fin.cons x (Fin.tail v)))) (Uh.imp (uh_T _) ?_), fun s v => ?_⟩
  · refine (h1.sb (Fin.cons 1 (Fin.cons 0 fun i => i.succ.succ))).cg fun v => iff_of_eq (congrArg Q ?_)
    funext i; refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => rfl) i) i
  · have e : ∀ x, (Fin.cons s (Fin.cons (cH x) fun i => cH (v i)) : Fin (k + 2) → Hf) = Fin.cons s fun i => cH ((Fin.cons x v : Fin (k + 1) → Tt) i) := fun x => by
      funext i; refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => rfl) i) i
    simp only [Fin.cons_zero, Fin.tail_cons]
    constructor
    · intro h x; have := h _ ⟨x, rfl⟩; rw [e, h2] at this; simpa only [Fin.tail_cons, Fin.cons_zero] using this
    · rintro h _ ⟨x, rfl⟩; rw [e, h2]; simpa only [Fin.tail_cons, Fin.cons_zero] using h x
theorem Dr.ex {R : Hf → (Fin k → Tt) → Tt → Prop} (h : Dr (k + 1) fun s v => R s (Fin.tail v) (v 0)) : Dr k fun s v => ∃ x, R s v x :=
  (Dr.all (R := fun s v x => ¬ R s v x) h.not).not.cg fun s v => by simp
theorem Dr.sb (h : Dr k R) (f : Fin k → Fin m) : Dr m fun s v => R s (v ∘ f) := by
  obtain ⟨Q, h1, h2⟩ := h
  refine ⟨_, h1.sb (Fin.cons 0 fun i => (f i).succ), fun s v => Iff.trans (iff_of_eq (congrArg Q ?_)) (h2 s (v ∘ f))⟩
  funext i; refine Fin.cases rfl (fun i => rfl) i
/-- The parameter is quantified. -/
theorem Dr.exS (h : Dr k R) : Dc k fun v => ∃ s, R s v := by
  obtain ⟨Q, h1, h2⟩ := h
  refine ⟨fun v => ∃ s, Q (Fin.cons s (Fin.tail v)), Uh.ex (R := fun v s => Q (Fin.cons s (Fin.tail v))) ?_, fun s v => exists_congr fun x => ?_⟩
  · refine (h1.sb (Fin.cons 0 fun i => i.succ.succ)).cg fun v => iff_of_eq (congrArg Q ?_)
    funext i; refine Fin.cases rfl (fun i => rfl) i
  · rw [Fin.tail_cons]; exact h2 x v
theorem Dr.tr : Dr k fun _ _ => True := ⟨fun _ => True, ⟨.all (.eq 0 0), fun _ => ⟨fun _ => trivial, fun _ _ => rfl⟩⟩, fun _ _ => Iff.rfl⟩
theorem Dr.fa : Dr k fun _ _ => False := Dr.tr.not.cg fun _ _ => by simp
/-- A fixed proposition. -/
theorem Dr.ct (p : Prop) : Dr k fun _ _ => p := by by_cases h : p; exacts [Dr.tr.cg fun _ _ => by simp [h], Dr.fa.cg fun _ _ => by simp [h]]
theorem Dr.pat (p : Pat k) (i : Fin k) (f : (Fin k → Tt) → Tt) (h : ∀ v, p.sub (fun j => cT (v j)) = cT (f v)) : Dr k fun _ v => v i = f v := by
  refine ⟨fun v => Lb.PS Ef p (v i.succ) (Fin.tail v), (Uh.of (un_ps p)).sb (Fin.cons i.succ fun j => j.succ) |>.cg fun v => Iff.rfl, fun s v => ?_⟩
  refine (ps_iff (fun j => cT (v j)) p (cH (v i))).trans ?_
  rw [h]; exact ⟨fun h => cH_inj h, fun h => congrArg cH h⟩
theorem Dr.oo (i : Fin k) : Dr k fun _ v => v i = Tt.oo := Dr.pat (.nd (tgP 0) .lf) i _ fun v => by simp only [Pat.sub, tgP_sub, cT]
theorem Dr.kk (i : Fin k) : Dr k fun _ v => v i = Tt.kk := Dr.pat (.nd (tgP 1) .lf) i _ fun v => by simp only [Pat.sub, tgP_sub, cT]
theorem Dr.w (i j : Fin k) : Dr k fun _ v => v i = Tt.w (v j) := Dr.pat (.nd (tgP 2) (.v j)) i (fun v => Tt.w (v j)) fun v => by simp only [Pat.sub, tgP_sub, cT]
theorem Dr.nx (i j : Fin k) : Dr k fun _ v => v i = Tt.nx (v j) := Dr.pat (.nd (tgP 3) (.v j)) i (fun v => Tt.nx (v j)) fun v => by simp only [Pat.sub, tgP_sub, cT]
theorem Dr.cons (i j l : Fin k) : Dr k fun _ v => v i = Tt.cons (v j) (v l) :=
  Dr.pat (.nd (tgP 4) (.nd (.v j) (.v l))) i (fun v => Tt.cons (v j) (v l)) fun v => by simp only [Pat.sub, tgP_sub, cT]
theorem Dr.ps (i j l q : Fin k) : Dr k fun _ v => v i = Tt.ps (v j) (v l) (v q) :=
  Dr.pat (.nd (tgP 5) (.nd (.v j) (.nd (.v l) (.v q)))) i (fun v => Tt.ps (v j) (v l) (v q)) fun v => by simp only [Pat.sub, tgP_sub, cT]
theorem Dc.s1 {R : Tt → Prop} (h : Dc 1 fun v => R (v 0)) (i : Fin k) : Dr k fun _ v => R (v i) := h.sb fun _ => i
theorem Dc.s2 {R : Tt → Tt → Prop} (h : Dc 2 fun v => R (v 0) (v 1)) (i j : Fin k) : Dr k fun _ v => R (v i) (v j) := h.sb ![i, j]
theorem Dc.s3 {R : Tt → Tt → Tt → Prop} (h : Dc 3 fun v => R (v 0) (v 1) (v 2)) (i j l : Fin k) : Dr k fun _ v => R (v i) (v j) (v l) := h.sb ![i, j, l]
theorem Dc.s4 {R : Tt → Tt → Tt → Tt → Prop} (h : Dc 4 fun v => R (v 0) (v 1) (v 2) (v 3)) (i j l q : Fin k) : Dr k fun _ v => R (v i) (v j) (v l) (v q) := h.sb ![i, j, l, q]
end
/-- Triples in a set. -/
def S3 (s : Hf) (a b c : Tt) : Prop := ∃ t, t = ps a b c ∧ Ef (cH t) s
theorem S3_iff {s : Hf} {a b c : Tt} : S3 s a b c ↔ Ef (cH (ps a b c)) s := ⟨fun ⟨t, h, h1⟩ => h ▸ h1, fun h => ⟨_, rfl, h⟩⟩
theorem Dr.S3 {k : ℕ} (i j l : Fin k) : Dr k fun s v => S3 s (v i) (v j) (v l) :=
  Dr.ex (R := fun s v t => t = Tt.ps (v i) (v j) (v l) ∧ Ef (cH t) s) ((Dr.ps 0 i.succ j.succ l.succ).and (Dr.inS 0))

macro "dt" t:term : tactic => `(tactic| first | exact Dc.s4 $t _ _ _ _ | exact Dc.s3 $t _ _ _ | exact Dc.s2 $t _ _ | exact Dc.s1 $t _)
macro "dr1" : tactic => `(tactic| first
  | exact Dr.oo _ | exact Dr.kk _ | exact Dr.w _ _ | exact Dr.nx _ _ | exact Dr.cons _ _ _ | exact Dr.ps _ _ _ _ | exact Dr.S3 _ _ _ | exact Dr.inS _
  | exact Dr.eq _ _ | exact Dr.tr | exact Dr.fa
  | with_reducible refine Dr.and ?_ ?_ | with_reducible refine Dr.or ?_ ?_ | with_reducible refine Dr.iff ?_ ?_
  | with_reducible refine Dr.not ?_ | with_reducible refine Dr.ex ?_ | with_reducible refine Dr.imp ?_ ?_ | with_reducible refine Dr.all ?_ | exact Dr.ct _)
/-- Definability by the closure lemmas; the terms are facts `Dc _ (fun v => R (v 0) (v 1))`. -/
syntax "dr" "[" term,* "]" : tactic
macro_rules
  | `(tactic| dr [$as,*]) => `(tactic| repeat' first $[| dt $as]* | dr1)
/-- `x` is the term `t`. -/
def Is (t x : Tt) : Prop := x = t
/-- Every single term is definable. -/
theorem dc_is : ∀ t : Tt, Dc 1 fun v => Is t (v 0)
  | oo => Dr.oo 0
  | kk => Dr.kk 0
  | w x => (show Dc 1 fun v => ∃ y, Is x y ∧ v 0 = w y by have := dc_is x; dr [this]).cg fun _ v => by simp [Is]
  | nx x => (show Dc 1 fun v => ∃ y, Is x y ∧ v 0 = nx y by have := dc_is x; dr [this]).cg fun _ v => by simp [Is]
  | cons p r => (show Dc 1 fun v => ∃ y, Is p y ∧ ∃ z, Is r z ∧ v 0 = cons y z by have := dc_is p; have h2 := dc_is r; dr [this, h2]).cg fun _ v => by simp [Is]
  | ps π d s => (show Dc 1 fun v => ∃ y, Is π y ∧ ∃ z, Is d z ∧ ∃ u, Is s u ∧ v 0 = ps y z u by
      have := dc_is π; have h2 := dc_is d; have h3 := dc_is s; dr [this, h2, h3]).cg fun _ v => by simp [Is]

/-! ## Recursion -/
/-- Sets of terms closed under subterms. -/
structure Clo (A : Tt → Prop) : Prop where
  o : A oo
  k : A kk
  w : ∀ x, A (w x) → A x
  n : ∀ x, A (nx x) → A x
  c : ∀ p r, A (cons p r) → A p ∧ A r
  p : ∀ π d s, A (ps π d s) → A π ∧ A d ∧ A s
/-- `x` is a subterm of one of `a, b, c`. -/
def Sb3 (a b c x : Tt) : Prop := ∀ A, Clo A → A a → A b → A c → A x
theorem clo_fin : ∀ t : Tt, ∃ A : Set Tt, A.Finite ∧ Clo A ∧ A t := by
  intro t
  have un : ∀ {A A' : Set Tt}, Clo A → Clo A' → Clo (A ∪ A' : Set Tt) := fun h h' =>
    ⟨Or.inl h.o, Or.inl h.k, fun x hx => hx.imp (h.w x) (h'.w x), fun x hx => hx.imp (h.n x) (h'.n x),
     fun p r hx => hx.elim (fun hx => (h.c p r hx).imp Or.inl Or.inl) fun hx => (h'.c p r hx).imp Or.inr Or.inr,
     fun π d s hx => hx.elim (fun hx => (h.p π d s hx).imp Or.inl (And.imp Or.inl Or.inl)) fun hx => (h'.p π d s hx).imp Or.inr (And.imp Or.inr Or.inr)⟩
  have ins : ∀ {A : Set Tt} {t : Tt}, Clo A → A.Finite → (∀ x, t = w x → A x) → (∀ x, t = nx x → A x) → (∀ p r, t = cons p r → A p ∧ A r) → (∀ π d s, t = ps π d s → A π ∧ A d ∧ A s) →
      ∃ A : Set Tt, A.Finite ∧ Clo A ∧ A t := fun {A t} h hf h1 h2 h3 h4 =>
    ⟨insert t A, hf.insert t, ⟨Or.inr h.o, Or.inr h.k, fun x hx => Or.inr (hx.elim (fun e => h1 x e.symm) (h.w x)), fun x hx => Or.inr (hx.elim (fun e => h2 x e.symm) (h.n x)),
      fun p r hx => (hx.elim (fun e => h3 p r e.symm) (h.c p r)).imp Or.inr Or.inr,
      fun π d s hx => (hx.elim (fun e => h4 π d s e.symm) (h.p π d s)).imp Or.inr (And.imp Or.inr Or.inr)⟩, Or.inl rfl⟩
  have em : Clo ({oo, kk} : Set Tt) := ⟨Or.inl rfl, Or.inr rfl, fun _ h => h.elim (fun h => by cases h) (fun h => by cases h), fun _ h => h.elim (fun h => by cases h) (fun h => by cases h),
    fun _ _ h => h.elim (fun h => by cases h) (fun h => by cases h), fun _ _ _ h => h.elim (fun h => by cases h) (fun h => by cases h)⟩
  have emf : ({oo, kk} : Set Tt).Finite := Set.toFinite _
  induction t with
  | oo => exact ⟨_, emf, em, Or.inl rfl⟩
  | kk => exact ⟨_, emf, em, Or.inr rfl⟩
  | w x ih => obtain ⟨A, h1, h2, h3⟩ := ih; exact ins h2 h1 (fun _ h => by cases h; exact h3) (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
  | nx x ih => obtain ⟨A, h1, h2, h3⟩ := ih; exact ins h2 h1 (fun _ h => by cases h) (fun _ h => by cases h; exact h3) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
  | cons p r i1 i2 =>
    obtain ⟨A, h1, h2, h3⟩ := i1; obtain ⟨A', h1', h2', h3'⟩ := i2
    exact ins (un h2 h2') (h1.union h1') (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h; exact ⟨Or.inl h3, Or.inr h3'⟩) (fun _ _ _ h => by cases h)
  | ps p r u i1 i2 i3 =>
    obtain ⟨A, h1, h2, h3⟩ := i1; obtain ⟨A', h1', h2', h3'⟩ := i2; obtain ⟨A'', h1'', h2'', h3''⟩ := i3
    exact ins (un h2 (un h2' h2'')) (h1.union (h1'.union h1'')) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ _ h => by cases h; exact ⟨Or.inl h3, Or.inr (Or.inl h3'), Or.inr (Or.inr h3'')⟩)
/-- **Definition by recursion on subterms.** -/
theorem rec3 {P : Tt → Tt → Tt → Prop} (Φ : (Tt → Tt → Tt → Prop) → Tt → Tt → Tt → Prop) (rk : Tt → Tt → Tt → ℕ)
    (hP : ∀ a b c, P a b c ↔ Φ P a b c) (hd : Dr 3 fun s v => Φ (S3 s) (v 0) (v 1) (v 2))
    (hl : ∀ S S' a b c, (∀ a' b' c', rk a' b' c' < rk a b c → Sb3 a b c a' → Sb3 a b c b' → Sb3 a b c c' → (S a' b' c' ↔ S' a' b' c')) → (Φ S a b c ↔ Φ S' a b c)) :
    Dc 3 fun v => P (v 0) (v 1) (v 2) := by
  -- `w x ∈ s` : `x` is in the domain
  let D (s : Hf) (x : Tt) : Prop := ∃ t, t = w x ∧ Ef (cH t) s
  have hD : ∀ {s x}, D s x ↔ Ef (cH (w x)) s := fun {s x} => ⟨fun ⟨t, h, h1⟩ => h ▸ h1, fun h => ⟨_, rfl, h⟩⟩
  have dD : ∀ {k : ℕ} (i : Fin k), Dr k fun s v => D s (v i) := fun i => Dr.ex (R := fun s v t => t = Tt.w (v i) ∧ Ef (cH t) s) ((Dr.w 0 i.succ).and (Dr.inS 0))
  have dc : ∀ {k}, Dr k fun s _ => Clo (D s) := by
    intro k
    have h1 : Dr k fun s _ => ∀ x y, y = w x → D s y → D s x := by
      refine Dr.all (Dr.all (Dr.imp (Dr.w _ _) (Dr.imp (dD _) (dD _))))
    have h2 : Dr k fun s _ => ∀ x y, y = nx x → D s y → D s x := by
      refine Dr.all (Dr.all (Dr.imp (Dr.nx _ _) (Dr.imp (dD _) (dD _))))
    have h3 : Dr k fun s _ => ∀ p r y, y = cons p r → D s y → D s p ∧ D s r := by
      refine Dr.all (Dr.all (Dr.all (Dr.imp (Dr.cons _ _ _) (Dr.imp (dD _) ((dD _).and (dD _))))))
    have h4 : Dr k fun s _ => ∀ p r u y, y = ps p r u → D s y → D s p ∧ D s r ∧ D s u := by
      refine Dr.all (Dr.all (Dr.all (Dr.all (Dr.imp (Dr.ps _ _ _ _) (Dr.imp (dD _) ((dD _).and ((dD _).and (dD _))))))))
    have h5 : Dr k fun s _ => ∀ x, x = oo → D s x := Dr.all (Dr.imp (Dr.oo _) (dD _))
    have h6 : Dr k fun s _ => ∀ x, x = kk → D s x := Dr.all (Dr.imp (Dr.kk _) (dD _))
    refine (h5.and (h6.and (h1.and (h2.and (h3.and h4))))).cg fun s v => ?_
    exact ⟨fun ⟨o, k, a, b, c, d⟩ => ⟨o _ rfl, k _ rfl, fun x => a x _ rfl, fun x => b x _ rfl, fun x y => c x y _ rfl, fun x y z => d x y z _ rfl⟩,
      fun ⟨o, k, a, b, c, d⟩ => ⟨fun _ h => h ▸ o, fun _ h => h ▸ k, fun x _ h => h ▸ a x, fun x _ h => h ▸ b x, fun x y _ h => h ▸ c x y, fun x y z _ h => h ▸ d x y z⟩⟩
  have main : Dc 3 fun v => ∃ s, Clo (D s) ∧ (D s (v 0) ∧ D s (v 1) ∧ D s (v 2)) ∧
      (∀ a b c, D s a → D s b → D s c → (S3 s a b c ↔ Φ (S3 s) a b c)) ∧ S3 s (v 0) (v 1) (v 2) := by
    refine Dr.exS (dc.and (((dD 0).and ((dD 1).and (dD 2))).and (Dr.and ?_ (Dr.S3 0 1 2))))
    refine Dr.all (Dr.all (Dr.all (Dr.imp (dD _) (Dr.imp (dD _) (Dr.imp (dD _) (Dr.iff (Dr.S3 _ _ _) ?_))))))
    exact (hd.sb ![2, 1, 0]).cg fun s v => Iff.rfl
  refine main.cg fun _ v => ?_
  constructor
  · rintro ⟨s, hc, ⟨h0, h1, h2⟩, h3, h4⟩
    have key : ∀ n a b c, rk a b c = n → D s a → D s b → D s c → (S3 s a b c ↔ P a b c) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro a b c hn ha hb hc'
        rw [h3 a b c ha hb hc', hP]
        exact hl _ _ _ _ _ fun a' b' c' h5 h6 h7 h8 => ih _ (hn ▸ h5) _ _ _ rfl (h6 _ hc ha hb hc') (h7 _ hc ha hb hc') (h8 _ hc ha hb hc')
    exact (key _ _ _ _ rfl h0 h1 h2).1 h4
  · intro h
    obtain ⟨A, h1, h2, h3⟩ := clo_fin (ps (v 0) (v 1) (v 2))
    obtain ⟨g0, g1, g2⟩ := h2.p _ _ _ h3
    obtain ⟨s, hs⟩ := ef_fin (S := (fun x => cH (w x)) '' A ∪ (fun p : Tt × Tt × Tt => cH (ps p.1 p.2.1 p.2.2)) '' {p | p ∈ A ×ˢ A ×ˢ A ∧ P p.1 p.2.1 p.2.2})
      ((h1.image _).union (((h1.prod (h1.prod h1)).subset fun p hp => hp.1).image _))
    have eD : ∀ x, D s x ↔ A x := by
      intro x; rw [hD, hs]
      constructor
      · rintro (⟨y, hy, h⟩ | ⟨p, _, h⟩)
        · have := cH_inj h; injection this with this; exact this ▸ hy
        · have := cH_inj h; cases this
      · exact fun h => Or.inl ⟨x, h, rfl⟩
    have eS : ∀ a b c, S3 s a b c ↔ (A a ∧ A b ∧ A c) ∧ P a b c := by
      intro a b c; rw [S3_iff, hs]
      constructor
      · rintro (⟨y, _, h⟩ | ⟨p, hp, h⟩)
        · have := cH_inj h; cases this
        · have := cH_inj h; injection this with e1 e2 e3; exact ⟨⟨e1 ▸ hp.1.1, e2 ▸ hp.1.2.1, e3 ▸ hp.1.2.2⟩, by rw [← e1, ← e2, ← e3]; exact hp.2⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact Or.inr ⟨(a, b, c), ⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩
    have eD' : D s = A := funext fun x => propext (eD x)
    refine ⟨s, by rw [eD']; exact h2, by rw [eD']; exact ⟨g0, g1, g2⟩, fun a b c ha hb hc => ?_, (eS _ _ _).2 ⟨⟨g0, g1, g2⟩, h⟩⟩
    rw [eD'] at ha hb hc
    rw [eS, and_iff_right ⟨ha, hb, hc⟩, hP]
    refine hl _ _ _ _ _ fun a' b' c' _ h6 h7 h8 => ?_
    rw [eS, and_iff_right ⟨h6 _ h2 ha hb hc, h7 _ h2 ha hb hc, h8 _ h2 ha hb hc⟩]
/-- **Inductive definitions.** -/
theorem ind3 {P : Tt → Tt → Tt → Prop} (Φ : (Tt → Tt → Tt → Prop) → Tt → Tt → Tt → Prop)
    (hd : Dr 3 fun s v => Φ (S3 s) (v 0) (v 1) (v 2)) (mono : ∀ S S', (∀ a b c, S a b c → S' a b c) → ∀ a b c, Φ S a b c → Φ S' a b c)
    (snd : ∀ a b c, Φ P a b c → P a b c)
    (cmp : ∀ Ok : Tt → Tt → Tt → Prop, (∀ (L : List (Tt × Tt × Tt)) a b c, (∀ t ∈ L, Ok t.1 t.2.1 t.2.2) → Φ (fun a b c => (a, b, c) ∈ L) a b c → Ok a b c) → ∀ a b c, P a b c → Ok a b c) :
    Dc 3 fun v => P (v 0) (v 1) (v 2) := by
  obtain ⟨Q, hQ, hQ'⟩ := hd
  -- triples in a set, over `Hf`
  let M (u a b c : Hf) : Prop := ∃ t, Lb.PS Ef (.nd (tgP 5) (.nd (.v 0) (.nd (.v 1) (.v 2))) : Pat 3) t ![a, b, c] ∧ Ef t u
  have hM : ∀ {u a b c}, M u (cH a) (cH b) (cH c) ↔ Ef (cH (ps a b c)) u := by
    intro u a b c
    have e : (![cH a, cH b, cH c] : Fin 3 → Hf) = fun i => cB ((![cT a, cT b, cT c] : Fin 3 → BT) i) := by funext i; fin_cases i <;> rfl
    have e2 : ∀ t, Lb.PS Ef (.nd (tgP 5) (.nd (.v 0) (.nd (.v 1) (.v 2))) : Pat 3) t ![cH a, cH b, cH c] ↔ t = cH (ps a b c) := fun t => by
      rw [e, ps_iff]; simp only [Pat.sub, tgP_sub]; exact Iff.rfl
    exact ⟨fun ⟨t, h1, h2⟩ => (e2 t).1 h1 ▸ h2, fun h => ⟨_, (e2 _).2 rfl, h⟩⟩
  have dM : ∀ {k} (i j l q : Fin k), Uh k fun v => M (v i) (v j) (v l) (v q) := fun i j l q =>
    Uh.ex (R := fun v t => Lb.PS Ef (.nd (tgP 5) (.nd (.v 0) (.nd (.v 1) (.v 2))) : Pat 3) t ![v j, v l, v q] ∧ Ef t (v i))
      ((((Uh.of (un_ps (.nd (tgP 5) (.nd (.v 0) (.nd (.v 1) (.v 2))) : Pat 3))).sb (Fin.cons 0 ![j.succ, l.succ, q.succ])).cg fun v => by
        refine iff_of_eq (congrArg (Lb.PS Ef _ _) ?_); funext i; fin_cases i <;> rfl).and (Uh.mem 0 i.succ))
  have main : Uh 4 fun v => ∃ U, M U (v 1) (v 2) (v 3) ∧ ∀ S, (∀ a, IsT a → ∀ b, IsT b → ∀ c, IsT c → M U a b c → Q ![S, a, b, c] → M S a b c) → M S (v 1) (v 2) (v 3) := by
    refine Uh.ex (Uh.and (dM _ _ _ _) (Uh.all (Uh.imp (Uh.all (Uh.imp (uh_T _) (Uh.all (Uh.imp (uh_T _) (Uh.all (Uh.imp (uh_T _) (Uh.imp (dM _ _ _ _) (Uh.imp ?_ (dM _ _ _ _)))))))))
      (dM _ _ _ _))))
    refine (hQ.sb ![3, 2, 1, 0]).cg fun v => iff_of_eq (congrArg Q ?_)
    funext i; fin_cases i <;> rfl
  have hQ2 : ∀ S a b c, Q ![S, cH a, cH b, cH c] ↔ Φ (S3 S) a b c := fun S a b c => by
    rw [← show (Fin.cons S fun i => cH ((![a, b, c] : Fin 3 → Tt) i)) = ![S, cH a, cH b, cH c] by funext i; fin_cases i <;> rfl]
    exact hQ' S ![a, b, c]
  refine ⟨_, main, fun _ v => ?_⟩
  show (∃ U, M U (cH (v 0)) (cH (v 1)) (cH (v 2)) ∧ ∀ S, (∀ a, IsT a → ∀ b, IsT b → ∀ c, IsT c → M U a b c → Q ![S, a, b, c] → M S a b c) → M S (cH (v 0)) (cH (v 1)) (cH (v 2))) ↔ _
  constructor
  · rintro ⟨U, hU, h⟩
    obtain ⟨S, hS⟩ := ef_fin (S := {z | Ef z U ∧ ∃ a b c, z = cH (ps a b c) ∧ P a b c}) ((show {z | Ef z U}.Finite from fin_el U).subset fun z hz => hz.1)
    have eS : ∀ a b c, S3 S a b c → P a b c := by
      intro a b c h; rw [S3_iff, hS] at h
      obtain ⟨_, a', b', c', e, h⟩ := h
      have := cH_inj e; injection this with e1 e2 e3; rwa [e1, e2, e3]
    refine eS _ _ _ (S3_iff.2 (hM.1 (h S ?_)))
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ h1 h2
    refine hM.2 ((hS _).2 ⟨hM.1 h1, a, b, c, rfl, snd _ _ _ (mono _ _ eS _ _ _ ((hQ2 _ _ _ _).1 h2))⟩)
  · intro h
    let Ok (a b c : Tt) : Prop := ∃ V : Set Hf, V.Finite ∧ cH (ps a b c) ∈ V ∧ ∀ U : Hf, (∀ z ∈ V, Ef z U) → ∀ S,
      (∀ a, IsT a → ∀ b, IsT b → ∀ c, IsT c → M U a b c → Q ![S, a, b, c] → M S a b c) → Ef (cH (ps a b c)) S
    obtain ⟨V, h1, h2, h3⟩ := cmp Ok (fun L a b c hL hΦ => by
      have : ∃ V : Set Hf, V.Finite ∧ ∀ t ∈ L, ∀ U : Hf, (∀ z ∈ V, Ef z U) → ∀ S,
          (∀ a, IsT a → ∀ b, IsT b → ∀ c, IsT c → M U a b c → Q ![S, a, b, c] → M S a b c) → Ef (cH (ps t.1 t.2.1 t.2.2)) S := by
        clear hΦ
        induction L with
        | nil => exact ⟨∅, finite_empty, fun t ht => by cases ht⟩
        | cons t L ih =>
          obtain ⟨V, h1, _, h2⟩ := hL t List.mem_cons_self
          obtain ⟨W, h3, h4⟩ := ih fun b hb => hL b (List.mem_cons_of_mem _ hb)
          refine ⟨V ∪ W, h1.union h3, fun b hb U hU => ?_⟩
          rcases List.mem_cons.1 hb with rfl | hb
          · exact h2 U fun z hz => hU z (Or.inl hz)
          · exact h4 b hb U fun z hz => hU z (Or.inr hz)
      obtain ⟨V, h1, h2⟩ := this
      refine ⟨insert (cH (ps a b c)) V, h1.insert _, Or.inl rfl, fun U hU S hS => ?_⟩
      refine hM.1 (hS _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ (hM.2 (hU _ (Or.inl rfl))) ((hQ2 _ _ _ _).2 (mono _ _ (fun a b c h => S3_iff.2 (h2 _ h U (fun z hz => hU z (Or.inr hz)) S hS)) _ _ _ hΦ)))) _ _ _ h
    obtain ⟨U, hU⟩ := ef_fin h1
    exact ⟨U, hM.2 ((hU _).2 h2), fun S hS => hM.2 (h3 U (fun z hz => (hU z).2 hz) S hS)⟩
end ROCF.Nt
end

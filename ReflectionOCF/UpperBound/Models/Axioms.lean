import ReflectionOCF.UpperBound.Models.AxiomFormulas
import ReflectionOCF.Foundations.ProofTheoreticOrdinal

/-!
# Models of the axioms derived in the ramified calculus

`KPc M E c`: the axioms derived in `UpperBound.Embedding.Axioms1`–`UpperBound.Embedding.Axioms3`, for a structure `(M, E)` with a distinguished element `c` (for `L_Ω`).
`exists_modelN` (in `UpperBound.Main`): if a sentence about `c` is not derivable, it fails in such a structure.
`KPc.modelN` (in `UpperBound.Main`): every such structure with `RfN N` is a model of `KP + Π_N`-reflection.
-/
namespace ROCF
open G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

structure KPc (M : Type) (E : M → M → Prop) (c : M) : Prop where
  ext : ∀ x y : M, (∀ z, E z x ↔ E z y) → x = y
  found : ∀ {k : ℕ} (φ : G (k + 1)) (v : Fin k → M), (∀ x, (∀ y, E y x → SatG E φ (Fin.cons y v : Fin (k + 1) → M)) →
    SatG E φ (Fin.cons x v : Fin (k + 1) → M)) → ∀ x, SatG E φ (Fin.cons x v : Fin (k + 1) → M)
  pair : ∀ x y, SatG E G.pairS ![x, y]
  sep : ∀ {k : ℕ} (ψ : G (k + 2)), ψ.D0 → ∀ v, SatG E (.ex (.sB ψ)) v
  chi : SatG E G.chi fun _ => c
  om : SatG E (.bex 0 (G.chi.ren fun _ => 0) : G 1) fun _ => c
  sepc : ∀ {k : ℕ} (ψ : G (k + 2)), ψ.D0 → SatG E (G.allP (k + 1) (G.sepc ψ)) fun _ => c
  rf2 : ∀ {k : ℕ} (ψ : G (k + 2)), ψ.D0 → SatG E (G.allP k (.rf2 ψ)) fun _ => c

section Quot
variable (E : ℕ → ℕ → Prop) (hc : ∀ x y z, (∀ u, E u x ↔ E u y) → E x z → E y z)
def exS : Setoid ℕ := ⟨fun x y => ∀ u, E u x ↔ E u y, fun _ _ => Iff.rfl, fun h u => (h u).symm, fun h h' u => (h u).trans (h' u)⟩
def QM : Type := Quotient (exS E)
def qE : QM E → QM E → Prop := Quotient.lift₂ (s₁ := exS E) (s₂ := exS E) E fun a b a' b' h h' =>
  propext ⟨fun h1 => hc _ _ _ h ((h' _).1 h1), fun h1 => hc _ _ _ (fun u => (h u).symm) ((h' _).2 h1)⟩
def qm (x : ℕ) : QM E := Quotient.mk (exS E) x
theorem qm_surj : Function.Surjective (qm E) := Quotient.mk_surjective
theorem sat_q : ∀ {k : ℕ} (φ : G k) (e : Fin k → ℕ), SatG (qE E hc) φ (qm E ∘ e) ↔ SatG E φ e := by
  have h1 : ∀ {k : ℕ} (x : ℕ) (e : Fin k → ℕ), (Fin.cons (qm E x) (qm E ∘ e) : Fin (k + 1) → QM E) = qm E ∘ (Fin.cons x e : Fin (k + 1) → ℕ) := by
    intro k x e; funext i; refine Fin.cases rfl (fun i => ?_) i; simp
  intro k φ
  induction φ with
  | mem i j => exact fun e => Iff.rfl
  | neg φ ih => exact fun e => not_congr (ih e)
  | and φ ψ ih1 ih2 => exact fun e => and_congr (ih1 e) (ih2 e)
  | all φ ih =>
    exact fun e => ⟨fun h x => (ih _).1 (h1 x e ▸ h (qm E x)), fun h y => by
      obtain ⟨x, rfl⟩ := qm_surj E y; rw [h1]; exact (ih _).2 (h x)⟩
  | ball i φ ih =>
    exact fun e => ⟨fun h x hx => (ih _).1 (h1 x e ▸ h (qm E x) hx), fun h y hy => by
      obtain ⟨x, rfl⟩ := qm_surj E y; rw [h1]; exact (ih _).2 (h x hy)⟩
end Quot

/-! ## The axioms in readable form -/

section Sem
variable {M : Type*} (E : M → M → Prop)
/-- `s = {x, y}` -/
def Up (s x y : M) : Prop := ∀ u, E u s ↔ u = x ∨ u = y
/-- The closure conditions `chi`. -/
structure Ch (z : M) : Prop where
  tr : ∀ x, E x z → ∀ y, E y x → E y z
  pr : ∀ x, E x z → ∀ y, E y z → ∃ w, E w z ∧ Up E w x y
  un : ∀ x, E x z → ∃ w, E w z ∧ ∀ y, E y x → ∀ u, E u y → E u w
  em : ∃ x, E x z ∧ ∀ y, ¬ E y x
  un2 : ∀ x, E x z → ∀ y, E y z → ∃ w, E w z ∧ ∀ u, E u w ↔ E u x ∨ E u y
variable {E}
theorem ch_iff (ext : ∀ x y : M, (∀ z, E z x ↔ E z y) → x = y) {k : ℕ} {e : Fin 1 → M} : SatG E G.chi e ↔ Ch E (e 0) := by
  have heq : ∀ x y : M, ((∀ u, E u x → E u y) ∧ ∀ u, E u y → E u x) ↔ x = y := fun x y =>
    ⟨fun h => ext _ _ fun u => ⟨h.1 u, h.2 u⟩, by rintro rfl; exact ⟨fun _ h => h, fun _ h => h⟩⟩
  have h1 : SatG E G.tr1 e ↔ ∀ x, E x (e 0) → ∀ y, E y x → E y (e 0) := Iff.rfl
  have h2 : SatG E G.pr1 e ↔ ∀ x, E x (e 0) → ∀ y, E y (e 0) → ∃ w, E w (e 0) ∧ Up E w x y := by
    simp only [G.pr1, sat_ball, sat_bex, sat_and, sat_or, sat_eq, sat_mem]
    refine forall₂_congr fun x hx => forall₂_congr fun y hy => exists_congr fun w => and_congr Iff.rfl ?_
    show ((E x w ∧ E y w) ∧ ∀ u, E u w → ((∀ a, E a u → E a x) ∧ ∀ a, E a x → E a u) ∨ (∀ a, E a u → E a y) ∧ ∀ a, E a y → E a u) ↔ _
    simp only [heq]
    exact ⟨fun h u => ⟨h.2 u, by rintro (rfl | rfl); exacts [h.1.1, h.1.2]⟩, fun h => ⟨⟨(h x).2 (Or.inl rfl), (h y).2 (Or.inr rfl)⟩, fun u => (h u).1⟩⟩
  have h3 : SatG E G.un1 e ↔ ∀ x, E x (e 0) → ∃ w, E w (e 0) ∧ ∀ y, E y x → ∀ u, E u y → E u w := by
    simp only [G.un1, sat_ball, sat_bex, sat_mem]; exact Iff.rfl
  have h4 : SatG E G.em1 e ↔ ∃ x, E x (e 0) ∧ ∀ y, ¬ E y x := by
    simp only [G.em1, G.ff, sat_ball, sat_bex, sat_mem, sat_and, sat_neg, and_not_self]; exact Iff.rfl
  have h5 : SatG E G.un2 e ↔ ∀ x, E x (e 0) → ∀ y, E y (e 0) → ∃ w, E w (e 0) ∧ ∀ u, E u w ↔ E u x ∨ E u y := by
    simp only [G.un2, sat_ball, sat_bex, sat_and, sat_or, sat_mem]
    refine forall₂_congr fun x hx => forall₂_congr fun y hy => exists_congr fun w => and_congr Iff.rfl ?_
    show (((∀ u, E u x → E u w) ∧ ∀ u, E u y → E u w) ∧ ∀ u, E u w → E u x ∨ E u y) ↔ _
    exact ⟨fun h u => ⟨h.2 u, fun h' => h'.elim (h.1.1 u) (h.1.2 u)⟩, fun h => ⟨⟨fun u h' => (h u).2 (Or.inl h'), fun u h' => (h u).2 (Or.inr h')⟩, fun u => (h u).1⟩⟩
  simp only [G.chi, sat_and, h1, h2, h3, h4, h5]
  exact ⟨fun ⟨a, b, c, d, f⟩ => ⟨a, b, c, d, f⟩, fun ⟨a, b, c, d, f⟩ => ⟨a, b, c, d, f⟩⟩
theorem sat_allP : ∀ {k : ℕ} {θ : G (k + 1)} {e : Fin 1 → M}, SatG E (G.allP k θ) e ↔
    ∀ v : Fin (k + 1) → M, v (Fin.last k) = e 0 → (∀ i : Fin k, E (v i.castSucc) (e 0)) → SatG E θ v
  | 0, θ, e => ⟨fun h v h1 _ => by
      have : v = e := by funext i; rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0]; exact h1
      rw [this]; exact h, fun h => h e rfl fun i => i.elim0⟩
  | k + 1, θ, e => by
    rw [G.allP, sat_allP]
    constructor
    · intro h v h1 h2
      have h3 := h (Fin.tail v) (by show v (Fin.succ (Fin.last k)) = _; rw [Fin.succ_last]; exact h1)
        (fun i => by show E (v (Fin.succ i.castSucc)) _; rw [Fin.succ_castSucc]; exact h2 _) (v 0) (by
          show E (v 0) (v (Fin.succ (Fin.last k))); rw [Fin.succ_last, h1]; exact h2 0)
      rwa [Fin.cons_self_tail] at h3
    · intro h v h1 h2 x hx
      refine h _ (by rw [← Fin.succ_last, Fin.cons_succ]; exact h1) fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [← h1]; exact hx
      · rw [← Fin.succ_castSucc, Fin.cons_succ]; exact h2 i
theorem sat_sB {k : ℕ} {ψ : G (k + 2)} {y : M} {v : Fin (k + 1) → M} :
    SatG E (G.sB ψ) (Fin.cons y v : Fin (k + 2) → M) ↔ ∀ x, E x y ↔ E x (v 0) ∧ SatG E ψ (Fin.cons x v : Fin (k + 2) → M) := by
  have h1 : ∀ x, (Fin.cons x (Fin.cons y v : Fin (k + 2) → M) : Fin (k + 3) → M) ∘ G.sk = Fin.cons x v := by
    intro x; funext i; refine Fin.cases rfl (fun i => ?_) i; simp [G.sk]
  simp only [G.sB, sat_and, sat_ball, sat_imp, sat_ren, h1, sat_mem]
  show ((∀ x, E x y → E x (v 0) ∧ _) ∧ ∀ x, E x (v 0) → _ → E x y) ↔ _
  exact ⟨fun h x => ⟨h.1 x, fun h' => h.2 x h'.1 h'.2⟩, fun h => ⟨fun x => (h x).1, fun x h1 h2 => (h x).2 ⟨h1, h2⟩⟩⟩
end Sem

namespace KPc
variable {M : Type} {E : M → M → Prop} {c : M} (H : KPc M E c)
include H
theorem Pair (x y : M) : ∃ z, Ch E z ∧ E x z ∧ E y z := by
  have h := H.pair x y
  simp only [G.pairS, sat_ex, sat_and, sat_ren, sat_mem] at h
  obtain ⟨z, h1, h2, h3⟩ := h
  exact ⟨z, (ch_iff H.ext (k := 0)).1 h1, h2, h3⟩
theorem chC : Ch E c := (ch_iff H.ext (k := 0)).1 H.chi
theorem Om : ∃ z, E z c ∧ Ch E z := by
  have h := H.om
  simp only [sat_bex, sat_ren] at h
  obtain ⟨z, h1, h2⟩ := h
  exact ⟨z, h1, (ch_iff H.ext (k := 0)).1 h2⟩
theorem Sep {k : ℕ} (ψ : G (k + 2)) (h : ψ.D0) (w : M) (p : Fin k → M) :
    ∃ y, ∀ x, E x y ↔ E x w ∧ SatG E ψ (Fin.cons x (Fin.cons w p : Fin (k + 1) → M) : Fin (k + 2) → M) := by
  obtain ⟨y, hy⟩ := sat_ex.1 (H.sep ψ h (Fin.cons w p))
  exact ⟨y, sat_sB.1 hy⟩
theorem Sepc {k : ℕ} (ψ : G (k + 2)) (h : ψ.D0) (w : M) (p : Fin k → M) (hw : E w c) (hp : ∀ i, E (p i) c) :
    ∃ y, E y c ∧ ∀ x, E x y ↔ E x w ∧ SatG E ψ (Fin.cons x (Fin.cons w p : Fin (k + 1) → M) : Fin (k + 2) → M) := by
  have h1 := sat_allP.1 (H.sepc ψ h) (Fin.snoc (Fin.cons w p : Fin (k + 1) → M) c) (by simp) (fun i => by
    rw [Fin.snoc_castSucc]; exact Fin.cases hw hp i)
  rw [G.sepc, sat_bex] at h1
  obtain ⟨y, hy, h2⟩ := h1
  rw [Fin.snoc_last] at hy
  refine ⟨y, hy, ?_⟩
  rw [sat_ren] at h2
  have : (Fin.cons y (Fin.snoc (Fin.cons w p : Fin (k + 1) → M) c : Fin (k + 2) → M) : Fin (k + 3) → M) ∘
      (Fin.cons 0 (Fin.succ ∘ Fin.castSucc) : Fin (k + 2) → Fin (k + 3)) = Fin.cons y (Fin.cons w p) := by
    funext i; refine Fin.cases rfl (fun i => ?_) i
    simp only [Function.comp, Fin.cons_succ]
    exact Fin.snoc_castSucc (α := fun _ => M) c (Fin.cons w p) i
  rw [this] at h2
  exact sat_sB.1 h2
theorem sat_inZ {k : ℕ} {z : M} {v : Fin k → M} : SatG E G.inZ (Fin.cons z v : Fin (k + 1) → M) ↔ ∀ i, E (v i) z := by
  rw [G.inZ, sat_andL]
  constructor
  · intro h i
    have := h (.mem i.succ 0) ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩)
    simpa using this
  · intro h φ hφ
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hφ
    simpa using h i
theorem Refl2 {k : ℕ} (ψ : G (k + 2)) (h : ψ.D0) (v : Fin k → M) (hv : ∀ i, E (v i) c)
    (h1 : ∀ a, E a c → ∃ b, E b c ∧ SatG E ψ (Fin.cons b (Fin.cons a v : Fin (k + 1) → M) : Fin (k + 2) → M)) :
    ∃ z, E z c ∧ (∀ x, E x z → ∀ y, E y x → E y z) ∧ (∀ i, E (v i) z) ∧ ∀ a, E a z → ∃ b, E b z ∧
      SatG E ψ (Fin.cons b (Fin.cons a v : Fin (k + 1) → M) : Fin (k + 2) → M) := by
  have cv : ∀ e : Fin (k + 2) → M, SatG E (G.cov ψ) e ↔ SatG E ψ e := by
    intro e
    rw [G.cov, sat_and, sat_andL, and_iff_left_iff_imp]
    intro _ φ hφ
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hφ
    simp
  have h2 := sat_allP.1 (H.rf2 ψ h) (Fin.snoc v c) (by simp) (fun i => by rw [Fin.snoc_castSucc]; exact hv i)
  rw [G.rf2, sat_imp, sat_bex] at h2
  have h3 : SatG E (G.F2 ψ) (Fin.snoc v c : Fin (k + 1) → M) := by
    intro a ha
    rw [Fin.snoc_last] at ha
    obtain ⟨b, hb, h4⟩ := h1 a ha
    refine sat_bex.2 ⟨b, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]; exact hb
    · rw [sat_ren, cv]
      have : (Fin.cons b (Fin.cons a (Fin.snoc v c : Fin (k + 1) → M) : Fin (k + 2) → M) : Fin (k + 3) → M) ∘ Fin.castSucc =
          Fin.cons b (Fin.cons a v : Fin (k + 1) → M) := by
        funext i
        refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => ?_) i) i
        simp only [Function.comp, ← Fin.succ_castSucc, Fin.cons_succ]
        exact Fin.snoc_castSucc (α := fun _ => M) c v i
      rwa [this]
  obtain ⟨z, hz, h4⟩ := h2 h3
  rw [Fin.snoc_last] at hz
  have e1 : (Fin.cons z (Fin.snoc v c : Fin (k + 1) → M) : Fin (k + 2) → M) ∘ (Fin.cons 0 (Fin.succ ∘ Fin.castSucc) : Fin (k + 1) → Fin (k + 2)) = Fin.cons z v := by
    funext i; refine Fin.cases rfl (fun i => ?_) i
    simp only [Function.comp, Fin.cons_succ]
    exact Fin.snoc_castSucc (α := fun _ => M) c v i
  rw [sat_and, sat_and, sat_ren, sat_ren, sat_ren, e1, H.sat_inZ] at h4
  refine ⟨z, hz, h4.1, h4.2.1, fun a ha => ?_⟩
  obtain ⟨b, hb, h5⟩ := sat_bex.1 (h4.2.2 a ha)
  refine ⟨b, hb, ?_⟩
  rw [sat_ren, cv] at h5
  have : (Fin.cons b (Fin.cons a (Fin.cons z v : Fin (k + 1) → M) : Fin (k + 2) → M) : Fin (k + 3) → M) ∘ G.s2 =
      Fin.cons b (Fin.cons a v : Fin (k + 1) → M) := by
    unfold G.s2; rw [cons_comp, cons_comp]; rfl
  rwa [this] at h5
end KPc
end ROCF

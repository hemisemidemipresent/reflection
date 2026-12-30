import ReflectionOCF.UpperBound.Models.Axioms

/-!
# From strict formulas to all `Π_n` formulas

The reflection rules of the calculus only reflect formulas with one quantifier per block. `strict` reduces all `Π_n` formulas to
this form, using ordered pairs, in every structure with pairs.
-/
namespace ROCF
open G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- Extensionality. -/
def Ex {M : Type*} (E : M → M → Prop) : Prop := ∀ x y : M, (∀ z, E z x ↔ E z y) → x = y
/-- `p = (x, y)` (Kuratowski) -/
def Pr {M : Type*} (E : M → M → Prop) (p x y : M) : Prop :=
  (∃ s, E s p ∧ Up E s x x) ∧ (∃ t, E t p ∧ Up E t x y) ∧ ∀ u, E u p → Up E u x x ∨ Up E u x y

section Pairs
variable {M : Type*} {E : M → M → Prop}
theorem Up.uniq (h : Ex E) {s t x y : M} (h1 : Up E s x y) (h2 : Up E t x y) : s = t := h _ _ fun u => (h1 u).trans (h2 u).symm
theorem Pr.uniq (h : Ex E) {p q x y : M} (h1 : Pr E p x y) (h2 : Pr E q x y) : p = q := by
  have key : ∀ {p q}, Pr E p x y → Pr E q x y → ∀ u, E u p → E u q := by
    rintro p q h1 ⟨⟨s, hs, hs'⟩, ⟨t, ht, ht'⟩, _⟩ u hu
    rcases h1.2.2 u hu with h3 | h3
    · rwa [h3.uniq h hs']
    · rwa [h3.uniq h ht']
  exact h _ _ fun u => ⟨key h1 h2 u, key h2 h1 u⟩
theorem Pr.inj {p x y x' y' : M} (h1 : Pr E p x y) (h2 : Pr E p x' y') : x = x' ∧ y = y' := by
  have hx : ∀ {x y x' y'}, Pr E p x y → Pr E p x' y' → x = x' := by
    rintro x y x' y' ⟨⟨s, hs, hs'⟩, _, _⟩ h2
    rcases h2.2.2 s hs with h3 | h3
    · have := (hs' x').1 ((h3 x').2 (Or.inl rfl)); tauto
    · have := (hs' x').1 ((h3 x').2 (Or.inl rfl)); tauto
  obtain rfl := hx h1 h2
  refine ⟨rfl, ?_⟩
  have hy : ∀ {y y'}, Pr E p x y → Pr E p x y' → y = x ∨ y = y' := by
    rintro y y' ⟨_, ⟨t, ht, ht'⟩, _⟩ h2
    rcases h2.2.2 t ht with h3 | h3
    · have := (h3 y).1 ((ht' y).2 (Or.inr rfl)); tauto
    · exact (h3 y).1 ((ht' y).2 (Or.inr rfl))
  rcases hy h1 h2 with h3 | h3
  · rcases hy h2 h1 with h4 | h4
    · rw [h3, h4]
    · exact h4.symm
  · exact h3
theorem Pr.mem {p x y : M} (h : Pr E p x y) : ∃ t, E t p ∧ E x t ∧ E y t := by
  obtain ⟨_, ⟨t, ht, ht'⟩, _⟩ := h
  exact ⟨t, ht, (ht' x).2 (Or.inl rfl), (ht' y).2 (Or.inr rfl)⟩
theorem pr_ex (h : ∀ x y, ∃ s, Up E s x y) (x y : M) : ∃ p, Pr E p x y := by
  obtain ⟨s, hs⟩ := h x x
  obtain ⟨t, ht⟩ := h x y
  obtain ⟨p, hp⟩ := h s t
  refine ⟨p, ⟨s, (hp s).2 (Or.inl rfl), hs⟩, ⟨t, (hp t).2 (Or.inr rfl), ht⟩, fun u hu => ?_⟩
  rcases (hp u).1 hu with rfl | rfl
  exacts [Or.inl hs, Or.inr ht]
theorem Ch.pair {z : M} (h : Ch E z) {x y : M} (hx : E x z) (hy : E y z) : ∃ p, E p z ∧ Pr E p x y := by
  obtain ⟨s, hs, hs'⟩ := h.pr x hx x hx
  obtain ⟨t, ht, ht'⟩ := h.pr x hx y hy
  obtain ⟨p, hp, hp'⟩ := h.pr s hs t ht
  refine ⟨p, hp, ⟨s, (hp' s).2 (Or.inl rfl), hs'⟩, ⟨t, (hp' t).2 (Or.inr rfl), ht'⟩, fun u hu => ?_⟩
  rcases (hp' u).1 hu with rfl | rfl
  exacts [Or.inl hs', Or.inr ht']
end Pairs

namespace G
def upF {n : ℕ} (s x y : Fin n) : G n := and (and (mem x s) (mem y s)) (ball s (or (eq 0 x.succ) (eq 0 y.succ)))
/-- `v_p = (v_x, v_y)` -/
def prG {n : ℕ} (p x y : Fin n) : G n := and (bex p (upF 0 x.succ x.succ)) (and (bex p (upF 0 x.succ y.succ))
  (ball p (or (upF 0 x.succ x.succ) (upF 0 x.succ y.succ))))
theorem d0_eq {n : ℕ} (i j : Fin n) : (eq i j).D0 := ⟨trivial, trivial⟩
theorem d0_up {n : ℕ} (s x y : Fin n) : (upF s x y).D0 := ⟨⟨trivial, trivial⟩, d0_eq _ _, d0_eq _ _⟩
theorem d0_pr {n : ℕ} (p x y : Fin n) : (prG p x y).D0 := ⟨d0_up _ _ _, d0_up _ _ _, d0_up _ _ _, d0_up _ _ _⟩
section
variable {M : Type*} {E : M → M → Prop} (h : Ex E) {n : ℕ} {e : Fin n → M}
include h
theorem s_eq {i j : Fin n} : SatG E (eq i j) e ↔ e i = e j := by
  rw [sat_eq]; exact ⟨fun h1 => h _ _ fun u => ⟨h1.1 u, h1.2 u⟩, fun h1 => by rw [h1]; exact ⟨fun _ h => h, fun _ h => h⟩⟩
theorem s_up {s x y : Fin n} : SatG E (upF s x y) e ↔ Up E (e s) (e x) (e y) := by
  simp only [upF, sat_and, sat_ball, sat_or, s_eq h, sat_mem, Fin.cons_zero, Fin.cons_succ]
  exact ⟨fun h1 u => ⟨h1.2 u, by rintro (rfl | rfl); exacts [h1.1.1, h1.1.2]⟩,
    fun h1 => ⟨⟨(h1 _).2 (Or.inl rfl), (h1 _).2 (Or.inr rfl)⟩, fun u => (h1 u).1⟩⟩
theorem s_pr {p x y : Fin n} : SatG E (prG p x y) e ↔ Pr E (e p) (e x) (e y) := by
  simp only [prG, sat_and, sat_ball, sat_bex, sat_or, s_up h, Fin.cons_zero, Fin.cons_succ]; exact Iff.rfl
end

/-- Translation of formulas with equality. -/
def trA : {n : ℕ} → Fml n → G n
  | _, .mem i j => mem i j
  | _, .eq i j => eq i j
  | _, .neg φ => neg (trA φ)
  | _, .and φ ψ => and (trA φ) (trA ψ)
  | _, .all φ => all (trA φ)
theorem s_trA {M : Type*} {E : M → M → Prop} (h : Ex E) : ∀ {n : ℕ} (φ : Fml n) (e : Fin n → M), SatG E (trA φ) e ↔ Fml.Sat E φ e
  | _, .mem i j, e => Iff.rfl
  | _, .eq i j, e => s_eq h
  | _, .neg φ, e => not_congr (s_trA h φ e)
  | _, .and φ ψ, e => and_congr (s_trA h φ e) (s_trA h ψ e)
  | _, .all φ, e => forall_congr' fun x => s_trA h φ _
/-- `Δ₀` formulas are equivalent to formulas with bounded quantifiers. -/
theorem d0_tr {n : ℕ} {φ : Fml n} (hφ : Fml.IsDelta0 φ) : ∃ ψ : G n, ψ.D0 ∧ ∀ (M : Type) (E : M → M → Prop), Ex E → ∀ e,
    (SatG E ψ e ↔ Fml.Sat E φ e) := by
  induction hφ with
  | mem i j => exact ⟨mem i j, trivial, fun M E h e => Iff.rfl⟩
  | eq i j => exact ⟨eq i j, d0_eq _ _, fun M E h e => s_eq h⟩
  | neg _ ih => obtain ⟨ψ, h0, h1⟩ := ih; exact ⟨neg ψ, h0, fun M E h e => not_congr (h1 M E h e)⟩
  | and _ _ ih1 ih2 =>
    obtain ⟨ψ, h0, h1⟩ := ih1
    obtain ⟨χ, h2, h3⟩ := ih2
    exact ⟨and ψ χ, ⟨h0, h2⟩, fun M E h e => and_congr (h1 M E h e) (h3 M E h e)⟩
  | @ball n i φ _ ih =>
    obtain ⟨ψ, h0, h1⟩ := ih
    refine ⟨ball i ψ, h0, fun M E h e => forall_congr' fun x => ?_⟩
    rw [h1 M E h]
    show _ ↔ ¬ (E x _ ∧ ¬ _)
    rw [Fin.cons_succ]; tauto

/-- Bounded formulas are absolute for transitive sets. -/
theorem s_inner {M : Type} {E : M → M → Prop} {z : M} (hz : ∀ x, E x z → ∀ y, E y x → E y z) : ∀ {n : ℕ} (φ : G n), φ.D0 →
    ∀ e : Fin n → {y // E y z}, SatG (inner E z) φ e ↔ SatG E φ fun i => (e i).1
  | _, .mem i j, _, e => Iff.rfl
  | _, .neg φ, h, e => not_congr (s_inner hz φ h e)
  | _, .and φ ψ, h, e => and_congr (s_inner hz φ h.1 e) (s_inner hz ψ h.2 e)
  | _, .ball i φ, h, e => by
    have hc : ∀ x : {y // E y z}, (fun j => ((Fin.cons x e : Fin (_ + 1) → {y // E y z}) j).1) = Fin.cons x.1 fun i => (e i).1 := by
      intro x; funext j; refine Fin.cases rfl (fun j => ?_) j; simp
    constructor
    · intro h1 x hx
      have h2 := (s_inner hz φ h _).1 (h1 ⟨x, hz _ (e i).2 x hx⟩ hx)
      rwa [hc] at h2
    · intro h1 x hx
      rw [s_inner hz φ h, hc]; exact h1 x.1 hx

/-- Strict classes: one quantifier per block, then a bounded formula. -/
inductive St : Bool → ℕ → {n : ℕ} → G n → Prop
  | z {b : Bool} {n : ℕ} {φ : G n} : φ.D0 → St b 0 φ
  | a {k n : ℕ} {φ : G (n + 1)} : St false k φ → St true (k + 1) (all φ)
  | e {k n : ℕ} {φ : G (n + 1)} : St true k φ → St false (k + 1) (ex φ)
theorem St.ren {b : Bool} {k n : ℕ} {φ : G n} (h : St b k φ) : ∀ {m : ℕ} (f : Fin n → Fin m), St b k (φ.ren f) := by
  induction h with
  | z h => exact fun f => .z (d0_ren f _ h)
  | a _ ih => exact fun f => .a (ih _)
  | e _ ih => exact fun f => .e (ih _)
theorem s2_env {M : Type*} {n : ℕ} (w x a : M) (e : Fin n → M) :
    (Fin.cons w (Fin.cons x (Fin.cons a e : Fin (n + 1) → M) : Fin (n + 2) → M) : Fin (n + 3) → M) ∘ s2 = Fin.cons w (Fin.cons x e : Fin (n + 1) → M) := by
  unfold s2; rw [cons_comp, cons_comp]; rfl

/-- Decoding a pair in the matrix. -/
theorem dec {b : Bool} {k m : ℕ} {χ : G m} (hχ : St b k χ) : ∀ {m' : ℕ} (ρ : Fin m → Fin (m' + 2)) (p : Fin m') (t : Bool),
    ∃ χ' : G m', St b k χ' ∧ ∀ (N : Type) (E : N → N → Prop), Nonempty N → Ex E → ∀ e' : Fin m' → N,
      (∀ x w, Pr E (e' p) x w → (SatG E χ' e' ↔ SatG E χ ((Fin.cons w (Fin.cons x e' : Fin (m' + 1) → N) : Fin (m' + 2) → N) ∘ ρ))) ∧
      ((¬ ∃ x w, Pr E (e' p) x w) → (SatG E χ' e' ↔ t = true)) := by
  have henv : ∀ {m m' : ℕ} (ρ : Fin m → Fin (m' + 2)) {N : Type} (w x a : N) (e' : Fin m' → N),
      (Fin.cons w (Fin.cons x (Fin.cons a e' : Fin (m' + 1) → N) : Fin (m' + 2) → N) : Fin (m' + 3) → N) ∘
        (Fin.cons 2 (s2 ∘ ρ) : Fin (m + 1) → Fin (m' + 3)) = Fin.cons a ((Fin.cons w (Fin.cons x e' : Fin (m' + 1) → N) : Fin (m' + 2) → N) ∘ ρ) := by
    intro m m' ρ N w x a e'
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    have := congrFun (s2_env w x a e') (ρ i)
    simpa using this
  induction hχ with
  | @z b n δ h0 =>
    intro m' ρ p t
    let q : G (m' + 3) := prG p.succ.succ.succ 1 0
    have hq : ∀ {N : Type} {E : N → N → Prop}, Ex E → ∀ (w x s : N) (e' : Fin m' → N),
        SatG E q (Fin.cons w (Fin.cons x (Fin.cons s e' : Fin (m' + 1) → N) : Fin (m' + 2) → N)) ↔ Pr E (e' p) x w := by
      intro N E h w x s e'
      rw [s_pr h]; exact Iff.rfl
    have hb : ∀ {N : Type} {E : N → N → Prop} {P x w : N}, Pr E P x w → ∃ s, E s P ∧ E x s ∧ E w s := fun h => h.mem
    cases t with
    | true =>
      refine ⟨ball p (ball 0 (ball 1 (imp q (δ.ren (s2 ∘ ρ))))), .z ⟨d0_pr _ _ _, d0_ren _ _ h0⟩, fun N E _ hE e' => ?_⟩
      have key : SatG E (ball p (ball 0 (ball 1 (imp q (δ.ren (s2 ∘ ρ)))))) e' ↔ ∀ s, E s (e' p) → ∀ x, E x s → ∀ w, E w s →
          Pr E (e' p) x w → SatG E δ ((Fin.cons w (Fin.cons x e' : Fin (m' + 1) → N) : Fin (m' + 2) → N) ∘ ρ) := by
        simp only [sat_ball, sat_imp, hq hE, sat_ren, ← Function.comp_assoc, s2_env]; exact Iff.rfl
      rw [key]
      constructor
      · intro x w hp
        constructor
        · intro h; obtain ⟨s, h1, h2, h3⟩ := hb hp; exact h s h1 x h2 w h3 hp
        · intro h s _ x' _ w' _ hp'
          obtain ⟨rfl, rfl⟩ := hp.inj hp'; exact h
      · intro h; exact ⟨fun _ => rfl, fun _ s _ x _ w _ hp => absurd ⟨x, w, hp⟩ h⟩
    | false =>
      refine ⟨bex p (bex 0 (bex 1 (and q (δ.ren (s2 ∘ ρ))))), .z ⟨d0_pr _ _ _, d0_ren _ _ h0⟩, fun N E _ hE e' => ?_⟩
      have key : SatG E (bex p (bex 0 (bex 1 (and q (δ.ren (s2 ∘ ρ)))))) e' ↔ ∃ s, E s (e' p) ∧ ∃ x, E x s ∧ ∃ w, E w s ∧
          Pr E (e' p) x w ∧ SatG E δ ((Fin.cons w (Fin.cons x e' : Fin (m' + 1) → N) : Fin (m' + 2) → N) ∘ ρ) := by
        simp only [sat_bex, sat_and, hq hE, sat_ren, ← Function.comp_assoc, s2_env]; exact Iff.rfl
      rw [key]
      constructor
      · intro x w hp
        constructor
        · rintro ⟨s, _, x', _, w', _, hp', h⟩
          obtain ⟨rfl, rfl⟩ := hp.inj hp'; exact h
        · intro h; obtain ⟨s, h1, h2, h3⟩ := hb hp; exact ⟨s, h1, x, h2, w, h3, hp, h⟩
      · intro h
        exact ⟨fun ⟨s, _, x, _, w, _, hp, _⟩ => absurd ⟨x, w, hp⟩ h, fun h => absurd h (by simp)⟩
  | a _ ih =>
    intro m' ρ p t
    obtain ⟨χ', h1, h2⟩ := ih (Fin.cons 2 (s2 ∘ ρ)) p.succ t
    refine ⟨all χ', .a h1, fun N E hN hE e' => ⟨fun x w hp => forall_congr' fun a => ?_, fun h => ?_⟩⟩
    · rw [(h2 N E hN hE (Fin.cons a e')).1 x w (by simpa using hp), henv]
    · have h3 : ∀ a, SatG E χ' (Fin.cons a e' : Fin (m' + 1) → N) ↔ t = true := fun a => (h2 N E hN hE (Fin.cons a e')).2 (by simpa using h)
      rw [sat_all]; simp only [h3]; exact ⟨fun h => h hN.some, fun h _ => h⟩
  | e _ ih =>
    intro m' ρ p t
    obtain ⟨χ', h1, h2⟩ := ih (Fin.cons 2 (s2 ∘ ρ)) p.succ t
    refine ⟨ex χ', .e h1, fun N E hN hE e' => ⟨fun x w hp => ?_, fun h => ?_⟩⟩
    · rw [sat_ex, sat_ex]
      refine exists_congr fun a => ?_
      rw [(h2 N E hN hE (Fin.cons a e')).1 x w (by simpa using hp), henv]
    · have h3 : ∀ a, SatG E χ' (Fin.cons a e' : Fin (m' + 1) → N) ↔ t = true := fun a => (h2 N E hN hE (Fin.cons a e')).2 (by simpa using h)
      rw [sat_ex]; simp only [h3]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hN.some, h⟩⟩

/-- **Every formula of the Lévy hierarchy has a strict form**, equivalent in all extensional structures with pairs. -/
theorem strict {b : Bool} {k n : ℕ} {φ : Fml n} (h : Fml.Levy b k φ) : ∃ ψ : G n, St b k ψ ∧
    ∀ (N : Type) (E : N → N → Prop), Nonempty N → Ex E → (∀ x y, ∃ s, Up E s x y) → ∀ e, (SatG E ψ e ↔ Fml.Sat E φ e) := by
  induction h with
  | zero b h =>
    obtain ⟨ψ, h0, h1⟩ := d0_tr h
    exact ⟨ψ, .z h0, fun N E _ hE _ e => h1 N E hE e⟩
  | @step b k n φ _ ih =>
    obtain ⟨ψ, h0, h1⟩ := ih
    cases b with
    | true =>
      refine ⟨all (ψ.ren Fin.succ), .a (h0.ren _), fun N E hN hE hp e => ?_⟩
      rw [← h1 N E hN hE hp e, sat_all]
      have : ∀ x : N, SatG E (ψ.ren Fin.succ) (Fin.cons x e : Fin (n + 1) → N) ↔ SatG E ψ e := fun x => by rw [sat_ren]; rfl
      simp only [this]; exact ⟨fun h => h hN.some, fun h _ => h⟩
    | false =>
      refine ⟨ex (ψ.ren Fin.succ), .e (h0.ren _), fun N E hN hE hp e => ?_⟩
      rw [← h1 N E hN hE hp e, sat_ex]
      have : ∀ x : N, SatG E (ψ.ren Fin.succ) (Fin.cons x e : Fin (n + 1) → N) ↔ SatG E ψ e := fun x => by rw [sat_ren]; rfl
      simp only [this]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hN.some, h⟩⟩
  | @all k n φ _ ih =>
    obtain ⟨ψ, h0, h1⟩ := ih
    cases h0 with
    | @a _ _ ψ h0 =>
      obtain ⟨χ, h2, h3⟩ := dec h0 (m' := n + 1) s2 0 true
      refine ⟨all χ, .a h2, fun N E hN hE hp e => ?_⟩
      constructor
      · intro h4 x
        refine (h1 N E hN hE hp (Fin.cons x e)).1 fun w => ?_
        obtain ⟨p, hp'⟩ := pr_ex hp x w
        have h5 := ((h3 N E hN hE (Fin.cons p e)).1 x w hp').1 (h4 p)
        rwa [s2_env] at h5
      · intro h4 p
        by_cases h5 : ∃ x w, Pr E p x w
        · obtain ⟨x, w, hp'⟩ := h5
          refine ((h3 N E hN hE (Fin.cons p e)).1 x w hp').2 ?_
          rw [s2_env]; exact (h1 N E hN hE hp (Fin.cons x e)).2 (h4 x) w
        · exact ((h3 N E hN hE (Fin.cons p e)).2 h5).2 rfl
  | @ex k n φ _ ih =>
    obtain ⟨ψ, h0, h1⟩ := ih
    cases h0 with
    | @e _ _ ψ h0 =>
      obtain ⟨χ, h2, h3⟩ := dec h0 (m' := n + 1) s2 0 false
      refine ⟨ex χ, .e h2, fun N E hN hE hp e => ?_⟩
      have hs : Fml.Sat E (Fml.ex φ) e ↔ ∃ x, Fml.Sat E φ (Fin.cons x e : Fin (n + 1) → N) := by simp [Fml.ex, Fml.Sat]
      rw [hs, sat_ex]
      constructor
      · rintro ⟨p, h4⟩
        by_cases h5 : ∃ x w, Pr E p x w
        · obtain ⟨x, w, hp'⟩ := h5
          have h6 := ((h3 N E hN hE (Fin.cons p e)).1 x w hp').1 h4
          rw [s2_env] at h6
          exact ⟨x, (h1 N E hN hE hp (Fin.cons x e)).1 (sat_ex.2 ⟨w, h6⟩)⟩
        · exact absurd (((h3 N E hN hE (Fin.cons p e)).2 h5).1 h4) (by simp)
      · rintro ⟨x, h4⟩
        obtain ⟨w, h5⟩ := sat_ex.1 ((h1 N E hN hE hp (Fin.cons x e)).2 h4)
        obtain ⟨p, hp'⟩ := pr_ex hp x w
        refine ⟨p, ((h3 N E hN hE (Fin.cons p e)).1 x w hp').2 ?_⟩
        rw [s2_env]; exact h5
end G

theorem inner_ex {M : Type} {E : M → M → Prop} (h : Ex E) {z : M} (hz : ∀ x, E x z → ∀ y, E y x → E y z) : Ex (inner E z) := by
  intro x y hxy
  refine Subtype.ext (h _ _ fun u => ⟨fun hu => ?_, fun hu => ?_⟩)
  · exact (hxy ⟨u, hz _ x.2 u hu⟩).1 hu
  · exact (hxy ⟨u, hz _ y.2 u hu⟩).2 hu

namespace KPc
variable {M : Type} {E : M → M → Prop} {c : M} (H : KPc M E c)
include H
theorem ups (x y : M) : ∃ s, Up E s x y := by
  obtain ⟨z, hz, hx, hy⟩ := H.Pair x y
  obtain ⟨s, _, hs⟩ := hz.pr x hx y hy
  exact ⟨s, hs⟩

/-- Everything except collection and reflection holds in all these structures. -/
theorem modelOf {n : ℕ} (hc : ∀ (k : ℕ) (φ : Fml (k + 2)), Fml.IsDelta0 φ → ∀ (p : Fin k → M) (w : M),
      (∀ x, E x w → ∃ y, Fml.Sat E φ (Fin.cons y (Fin.cons x p : Fin (k + 1) → M) : Fin (k + 2) → M)) →
      ∃ v, ∀ x, E x w → ∃ y, E y v ∧ Fml.Sat E φ (Fin.cons y (Fin.cons x p : Fin (k + 1) → M) : Fin (k + 2) → M))
    (hr : ∀ (k : ℕ) (φ : Fml k), Fml.Levy true n φ → ∀ p : Fin k → M, Fml.Sat E φ p →
      ∃ x, (∃ y, E y x) ∧ (∀ y, E y x → ∀ z, E z y → E z x) ∧ ∃ h : ∀ i, E (p i) x, Fml.Sat (inner E x) φ fun i => ⟨p i, h i⟩) : ModelKPRef E n where
  nonempty := ⟨c⟩
  ext := H.ext
  found := by
    intro k φ p h x
    rw [← s_trA H.ext]
    refine H.found (trA φ) p (fun x hx => ?_) x
    rw [s_trA H.ext]; exact h x fun y hy => (s_trA H.ext _ _).1 (hx y hy)
  pair x y := by obtain ⟨z, _, hx, hy⟩ := H.Pair x y; exact ⟨z, hx, hy⟩
  union x := by
    obtain ⟨z, hz, hx, _⟩ := H.Pair x x
    exact ⟨z, fun y hy u hu => hz.tr y (hz.tr x hx y hy) u hu⟩
  infinity := by
    obtain ⟨y, hy, _⟩ := H.chC.em
    refine ⟨c, ⟨y, hy⟩, fun y hy => ?_⟩
    obtain ⟨w, hw, h⟩ := H.chC.pr y hy y hy
    exact ⟨w, hw, (h y).2 (Or.inl rfl)⟩
  delta0_sep := by
    intro k φ hφ p w
    obtain ⟨ψ, h0, h1⟩ := d0_tr hφ
    obtain ⟨y, hy⟩ := H.Sep (ψ.ren sk) (d0_ren _ _ h0) w p
    refine ⟨y, fun x => (hy x).trans (and_congr Iff.rfl ?_)⟩
    rw [sat_ren, h1 M E H.ext]
    have : (Fin.cons x (Fin.cons w p : Fin (k + 1) → M) : Fin (k + 2) → M) ∘ sk = Fin.cons x p := by
      funext i; refine Fin.cases rfl (fun i => ?_) i; simp [sk]
    rw [this]
  delta0_coll := hc
  refl := hr

end KPc
end ROCF

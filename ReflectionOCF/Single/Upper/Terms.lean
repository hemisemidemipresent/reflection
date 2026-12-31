import ReflectionOCF.Single.NormalForm
import ReflectionOCF.Single.Upper.Successor
import ReflectionOCF.LowerBound.Terms.Terms

/-!
# Terms for the function `C`

Terms are trees: `oo` is `0`, `cons a b` is `C(a, b)`, `ps a b c` is `T^a·b + c`. `Lg T n x`: `x` is legal: normal forms with least second arguments, and all first arguments are below `T↑↑n`.
Legal terms with the same value are equal (`val_inj`).

`Cf x c`: `c` is a coefficient of `x`. `Nd θ x d`: `d` is one of the values `C(α, β)`, `α ≠ 0`, that `x` is built from, where values `≥ θ` are decomposed.
`hull_st`, `hull_in`: the connection with the hulls `H_s(κ)`.
-/
noncomputable section
open Ordinal Set
namespace ROCF.Single.Ct
open Nt.Tt
open Nt (Tt)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- Values. -/
def val (T : Ordinal.{0}) : Tt → Ordinal.{0}
  | oo => 0
  | cons a b => C T (val T a) (val T b)
  | ps a b c => T ^ val T a * val T b + val T c
  | _ => 0
/-- Legal terms. -/
def Lg (T : Ordinal.{0}) (n : ℕ) : Tt → Prop
  | oo => True
  | cons a b => Lg T n a ∧ Lg T n b ∧ b.isO ∧ val T a < twr T n ∧ Lst T (val T a) (val T b)
  | ps a b c => Lg T n a ∧ Lg T n b ∧ Lg T n c ∧ a ≠ oo ∧ b ≠ oo ∧ b.isO ∧ val T c < T ^ val T a
  | _ => False
/-- Coefficients. A value is its own coefficient. -/
def Cf : Tt → Tt → Prop
  | cons a b, c => c = cons a b
  | ps a b c', c => Cf a c ∨ c = b ∨ Cf c' c
  | _, _ => False
/-- Nodes over `θ`. -/
def Nd (T θ : Ordinal.{0}) : Tt → Tt → Prop
  | cons a b, d => (a = oo ∧ Nd T θ b d) ∨ (a ≠ oo ∧ (d = cons a b ∨ θ ≤ val T (cons a b) ∧ (Nd T θ a d ∨ Nd T θ b d)))
  | ps a b c, d => Nd T θ a d ∨ Nd T θ b d ∨ Nd T θ c d
  | _, _ => False
/-- Values with a nonzero first argument. -/
def Vt (T : Ordinal.{0}) (n : ℕ) (v : Tt) : Prop := Lg T n v ∧ ∃ a b, v = cons a b ∧ a ≠ oo

variable {T : Ordinal.{0}} {n : ℕ} {x y a b c d v : Tt} {θ κ κ' s : Ordinal.{0}}
section
variable (hL : Large T)
include hL
theorem lg_basic : ∀ {x}, Lg T n x → Ex T (val T x) ∧ (x.isO → val T x < T) ∧ (x ≠ oo → 0 < val T x) ∧ (¬ x.isO → T ≤ val T x)
  | oo, _ => ⟨.zero, fun _ => hL.limit.pos, fun h => absurd rfl h, fun h => absurd trivial h⟩
  | cons a b, h => by
    obtain ⟨h1, h2, h3, _⟩ := h
    have ea := (lg_basic h1).1
    have tb := (lg_basic h2).2.1 h3
    have := C_lt hL ea tb
    exact ⟨G.of_lt this trivial, fun _ => this, fun _ => (Ordinal.zero_le _).trans_lt (C_mem hL ea tb).1, fun h => absurd trivial h⟩
  | ps a b c, h => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    have a0 := (lg_basic h1).2.2.1 h4
    have b0 := (lg_basic h2).2.2.1 h5
    have hle := le_step hL.one (a := val T a) (c := val T c) b0
    have h8 : T ≤ T ^ val T a * val T b + val T c := by
      refine le_trans ?_ hle
      have := opow_le_opow_right (hL.limit.pos) (Order.one_le_iff_pos.2 a0)
      rwa [opow_one] at this
    exact ⟨.step (lg_basic h1).1 trivial b0 ((lg_basic h2).2.1 h6) (lg_basic h3).1 h7, fun h => h.elim, fun _ => hL.limit.pos.trans_le h8, fun _ => h8⟩
  | kk, h => h.elim
  | w _, h => h.elim
  | nx _, h => h.elim
theorem Lg.ex (h : Lg T n x) : Ex T (val T x) := (lg_basic hL h).1
theorem Lg.ltT (h : Lg T n x) (hx : x.isO) : val T x < T := (lg_basic hL h).2.1 hx
theorem Lg.pos (h : Lg T n x) (hx : x ≠ oo) : 0 < val T x := (lg_basic hL h).2.2.1 hx
theorem Lg.eq_oo (h : Lg T n x) : x = oo ↔ val T x = 0 := ⟨fun e => by subst e; rfl, fun e => by_contra fun h' => (h.pos hL h').ne' e⟩
theorem Lg.isO_iff (h : Lg T n x) : x.isO ↔ val T x < T := ⟨h.ltT hL, fun h1 => by_contra fun h2 => absurd h1 ((lg_basic hL h).2.2.2 h2).not_lt⟩
theorem val_inj : ∀ {x y}, Lg T n x → Lg T n y → val T x = val T y → x = y := by
  intro x
  induction x with
  | oo => intro y hx hy e; exact ((hy.eq_oo hL).2 e.symm).symm
  | cons a b i1 i2 =>
    intro y hx hy e
    cases y with
    | oo => exact (hx.eq_oo hL).2 e
    | cons a' b' =>
      have e1 := C_inj hL (hx.1.ex hL) (hy.1.ex hL) (hx.2.1.ltT hL hx.2.2.1) (hy.2.1.ltT hL hy.2.2.1) e
      have h1 := hx.2.2.2.2; have h2 := hy.2.2.2.2
      have e' : C T (val T a) (val T b) = C T (val T a') (val T b') := e
      rw [e1] at h1 e'
      rw [i1 hx.1 hy.1 e1, i2 hx.2.1 hy.2.1 (Lst.uniq hL h1 h2 e')]
    | ps a' b' c' => exact absurd (hx.ltT hL trivial) (not_lt.2 (e ▸ (lg_basic hL hy).2.2.2 (fun h => h)))
    | kk => exact hy.elim
    | w _ => exact hy.elim
    | nx _ => exact hy.elim
  | ps a b c i1 i2 i3 =>
    intro y hx hy e
    cases y with
    | oo => exact (hx.eq_oo hL).2 e
    | cons a' b' => exact absurd (hy.ltT hL trivial) (not_lt.2 (e ▸ (lg_basic hL hx).2.2.2 (fun h => h)))
    | ps a' b' c' =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hx
      obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hy
      obtain ⟨e1, e2, e3⟩ := step_inj hL.one (h2.pos hL h5) (h2.ltT hL h6) h7 (h2'.pos hL h5') (h2'.ltT hL h6') h7' e
      rw [i1 h1 h1' e1, i2 h2 h2' e2, i3 h3 h3' e3]
    | kk => exact hy.elim
    | w _ => exact hy.elim
    | nx _ => exact hy.elim
  | kk => intro y hx; exact hx.elim
  | w _ _ => intro y hx; exact hx.elim
  | nx _ _ => intro y hx; exact hx.elim
end

/-! ## Coefficients -/
theorem cf_lg : ∀ {x c}, Lg T n x → Cf x c → Lg T n c ∧ c.isO ∧ c ≠ oo
  | cons a b, c, h, h1 => by obtain rfl : c = cons a b := h1; exact ⟨h, trivial, fun h => by cases h⟩
  | ps a b c', c, h, h1 => by
    obtain ⟨g1, g2, g3, _, g5, g6, _⟩ := h
    rcases h1 with h1 | rfl | h1
    exacts [cf_lg g1 h1, ⟨g2, g6, g5⟩, cf_lg g3 h1]
theorem cf_sz : ∀ {x c}, Cf x c → c.sz ≤ x.sz
  | cons a b, c, h => by obtain rfl : c = cons a b := h; exact le_rfl
  | ps a b c', c, h => by
    simp only [Nt.Tt.sz]
    rcases h with h | rfl | h
    · have := cf_sz h; omega
    · omega
    · have := cf_sz h; omega
theorem cf_val (h : x.isO) (h0 : x ≠ oo) : Cf x c ↔ c = x := by
  cases x with
  | oo => exact absurd rfl h0
  | cons a b => exact Iff.rfl
  | _ => exact h.elim
theorem cf_self (h : x.isO) (h0 : x ≠ oo) : Cf x x := (cf_val h h0).2 rfl
theorem g_cf (hL : Large T) {X : Set Ordinal.{0}} : ∀ {x}, Lg T n x → (G T X (val T x) ↔ ∀ c, Cf x c → val T c ∈ X)
  | oo, _ => ⟨fun _ _ h => h.elim, fun _ => .zero⟩
  | cons a b, h => ⟨fun h1 c hc => by obtain rfl : c = cons a b := hc; exact h1.digit hL.one (h.ltT hL trivial) (h.pos hL fun h => by cases h).ne',
      fun h1 => G.of_lt (h.ltT hL trivial) (h1 _ rfl)⟩
  | ps a b c, h => by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
    have b0 := g2.pos hL g5; have bT := g2.ltT hL g6
    constructor
    · intro h c' hc'
      obtain ⟨k1, k2, k3⟩ := h.inv hL.one b0 bT g7 rfl
      rcases hc' with hc' | rfl | hc'
      exacts [(g_cf hL g1).1 k1 c' hc', k2, (g_cf hL g3).1 k3 c' hc']
    · exact fun h => .step ((g_cf hL g1).2 fun c' hc' => h c' (Or.inl hc')) (h b (Or.inr (Or.inl rfl))) b0 bT ((g_cf hL g3).2 fun c' hc' => h c' (Or.inr (Or.inr hc'))) g7
theorem cf_max (hL : Large T) : ∀ {x}, Lg T n x → x ≠ oo → ∃ a, Cf x a ∧ ∀ c, Cf x c → val T c ≤ val T a
  | oo, _, h => absurd rfl h
  | cons a b, h, _ => ⟨_, rfl, fun c hc => by obtain rfl : c = cons a b := hc; exact le_rfl⟩
  | ps a b c, h, _ => by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
    obtain ⟨m, h1, h2⟩ := cf_max hL g1 g4
    obtain ⟨m', h3, h4⟩ : ∃ m', Cf (ps a b c) m' ∧ val T m ≤ val T m' ∧ val T b ≤ val T m' := by
      rcases le_total (val T m) (val T b) with h | h
      exacts [⟨b, Or.inr (Or.inl rfl), h, le_rfl⟩, ⟨m, Or.inl h1, le_rfl, h⟩]
    have low : ∀ c', Cf a c' ∨ c' = b → val T c' ≤ val T m' := by
      rintro c' (h | rfl)
      exacts [(h2 c' h).trans h4.1, h4.2]
    by_cases hc : c = oo
    · subst hc
      refine ⟨m', h3, fun c' hc' => ?_⟩
      rcases hc' with h | h | h
      exacts [low c' (Or.inl h), low c' (Or.inr h), h.elim]
    · obtain ⟨m2, h5, h6⟩ := cf_max hL g3 hc
      rcases le_total (val T m') (val T m2) with h7 | h7
      · refine ⟨m2, Or.inr (Or.inr h5), fun c' hc' => ?_⟩
        rcases hc' with h | h | h
        exacts [(low c' (Or.inl h)).trans h7, (low c' (Or.inr h)).trans h7, h6 c' h]
      · refine ⟨m', h3, fun c' hc' => ?_⟩
        rcases hc' with h | h | h
        exacts [low c' (Or.inl h), low c' (Or.inr h), (h6 c' h).trans h7]

/-! ## Nodes -/
theorem nd_sz : ∀ {x d}, Nd T θ x d → d.sz ≤ x.sz
  | cons a b, d, h => by
    simp only [Nt.Tt.sz]
    rcases h with ⟨_, h⟩ | ⟨_, rfl | ⟨_, h | h⟩⟩
    · have := nd_sz h; omega
    · exact le_rfl
    · have := nd_sz h; omega
    · have := nd_sz h; omega
  | ps a b c, d, h => by
    simp only [Nt.Tt.sz]
    rcases h with h | h | h <;> (have := nd_sz h; omega)
theorem nd_V : ∀ {x d}, Lg T n x → Nd T θ x d → Vt T n d
  | cons a b, d, h, h1 => by
    rcases h1 with ⟨_, h1⟩ | ⟨h0, rfl | ⟨_, h1 | h1⟩⟩
    exacts [nd_V h.2.1 h1, ⟨h, a, b, rfl, h0⟩, nd_V h.1 h1, nd_V h.2.1 h1]
  | ps a b c, d, h, h1 => by rcases h1 with h1 | h1 | h1; exacts [nd_V h.1 h1, nd_V h.2.1 h1, nd_V h.2.2.1 h1]
theorem nd_cf : ∀ {x d}, Lg T n x → (Nd T θ x d ↔ ∃ c, Cf x c ∧ Nd T θ c d)
  | oo, d, _ => ⟨fun h => h.elim, fun ⟨_, h, _⟩ => h.elim⟩
  | cons a b, d, _ => ⟨fun h => ⟨_, rfl, h⟩, fun ⟨c, h, h1⟩ => by obtain rfl : c = cons a b := h; exact h1⟩
  | ps a b c, d, h => by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
    have i1 := nd_cf (d := d) g1; have i3 := nd_cf (d := d) g3
    constructor
    · rintro (h | h | h)
      · obtain ⟨c', h1, h2⟩ := i1.1 h; exact ⟨c', Or.inl h1, h2⟩
      · exact ⟨b, Or.inr (Or.inl rfl), h⟩
      · obtain ⟨c', h1, h2⟩ := i3.1 h; exact ⟨c', Or.inr (Or.inr h1), h2⟩
    · rintro ⟨c', h1 | rfl | h1, h2⟩
      exacts [Or.inl (i1.2 ⟨c', h1, h2⟩), Or.inr (Or.inl h2), Or.inr (Or.inr (i3.2 ⟨c', h1, h2⟩))]
/-- Nodes `≥ θ` are decomposed. -/
theorem nd_sub : ∀ {x}, Nd T θ x (cons a b) → θ ≤ val T (cons a b) → Nd T θ a d ∨ Nd T θ b d → Nd T θ x d
  | cons a' b', h, h1, h2 => by
    rcases h with ⟨h0, h⟩ | ⟨h0, h | ⟨h3, h | h⟩⟩
    · exact Or.inl ⟨h0, nd_sub h h1 h2⟩
    · cases h; exact Or.inr ⟨h0, Or.inr ⟨h1, h2⟩⟩
    · exact Or.inr ⟨h0, Or.inr ⟨h3, Or.inl (nd_sub h h1 h2)⟩⟩
    · exact Or.inr ⟨h0, Or.inr ⟨h3, Or.inr (nd_sub h h1 h2)⟩⟩
  | ps a' b' c', h, h1, h2 => by rcases h with h | h | h; exacts [Or.inl (nd_sub h h1 h2), Or.inr (Or.inl (nd_sub h h1 h2)), Or.inr (Or.inr (nd_sub h h1 h2))]
theorem nd_anti (h : κ ≤ κ') : ∀ {x}, Nd T κ' x d → Nd T κ x d
  | cons a b, h1 => by
    rcases h1 with ⟨h0, h1⟩ | ⟨h0, h1 | ⟨h2, h1⟩⟩
    exacts [Or.inl ⟨h0, nd_anti h h1⟩, Or.inr ⟨h0, Or.inl h1⟩, Or.inr ⟨h0, Or.inr ⟨h.trans h2, h1.imp (nd_anti h) (nd_anti h)⟩⟩]
  | ps a b c, h1 => by rcases h1 with h1 | h1 | h1; exacts [Or.inl (nd_anti h h1), Or.inr (Or.inl (nd_anti h h1)), Or.inr (Or.inr (nd_anti h h1))]
/-- If the nodes below `κ'` are below `κ ≤ κ'`, then the nodes over `κ` are those over `κ'`. -/
theorem nd_shift : ∀ {x}, (∀ e, Nd T κ' x e → val T e < κ' → val T e < κ) → Nd T κ x d → Nd T κ' x d
  | cons a b, h, h1 => by
    rcases h1 with ⟨h0, h1⟩ | ⟨h0, h1 | ⟨h2, h1⟩⟩
    · exact Or.inl ⟨h0, nd_shift (fun e he => h e (Or.inl ⟨h0, he⟩)) h1⟩
    · exact Or.inr ⟨h0, Or.inl h1⟩
    · have h3 : κ' ≤ val T (cons a b) := not_lt.1 fun h3 => absurd (h _ (Or.inr ⟨h0, Or.inl rfl⟩) h3) h2.not_lt
      refine Or.inr ⟨h0, Or.inr ⟨h3, h1.imp (nd_shift fun e he => ?_) (nd_shift fun e he => ?_)⟩⟩
      exacts [h e (Or.inr ⟨h0, Or.inr ⟨h3, Or.inl he⟩⟩), h e (Or.inr ⟨h0, Or.inr ⟨h3, Or.inr he⟩⟩)]
  | ps a b c, h, h1 => by
    rcases h1 with h1 | h1 | h1
    exacts [Or.inl (nd_shift (fun e he => h e (Or.inl he)) h1), Or.inr (Or.inl (nd_shift (fun e he => h e (Or.inr (Or.inl he))) h1)),
      Or.inr (Or.inr (nd_shift (fun e he => h e (Or.inr (Or.inr he))) h1))]
/-- Nodes `< θ` have a largest element. -/
theorem nd_max (θ' : Ordinal.{0}) : ∀ x, (∃ d, Nd T θ x d ∧ val T d < θ') → ∃ m, (Nd T θ x m ∧ val T m < θ') ∧ ∀ d, Nd T θ x d → val T d < θ' → val T d ≤ val T m := by
  have un : ∀ {P Q R : Tt → Prop}, (∀ d, R d ↔ P d ∨ Q d) → ((∃ d, P d) → ∃ m, P m ∧ ∀ d, P d → val T d ≤ val T m) → ((∃ d, Q d) → ∃ m, Q m ∧ ∀ d, Q d → val T d ≤ val T m) →
      (∃ d, R d) → ∃ m, R m ∧ ∀ d, R d → val T d ≤ val T m := by
    intro P Q R hR h1 h2 h
    by_cases hP : ∃ d, P d
    · obtain ⟨m, m1, m2⟩ := h1 hP
      by_cases hQ : ∃ d, Q d
      · obtain ⟨m', m3, m4⟩ := h2 hQ
        rcases le_total (val T m) (val T m') with h | h
        · exact ⟨m', (hR _).2 (Or.inr m3), fun d hd => ((hR d).1 hd).elim (fun h' => (m2 d h').trans h) (m4 d)⟩
        · exact ⟨m, (hR _).2 (Or.inl m1), fun d hd => ((hR d).1 hd).elim (m2 d) fun h' => (m4 d h').trans h⟩
      · exact ⟨m, (hR _).2 (Or.inl m1), fun d hd => ((hR d).1 hd).elim (m2 d) fun h' => absurd ⟨d, h'⟩ hQ⟩
    · obtain ⟨d, hd⟩ := h
      obtain ⟨m, m1, m2⟩ := h2 ⟨d, ((hR d).1 hd).resolve_left fun h => hP ⟨d, h⟩⟩
      exact ⟨m, (hR _).2 (Or.inr m1), fun d hd => ((hR d).1 hd).elim (fun h => absurd ⟨d, h⟩ hP) (m2 d)⟩
  have key : ∀ x, (∃ d, Nd T θ x d ∧ val T d < θ') → ∃ m, (Nd T θ x m ∧ val T m < θ') ∧ ∀ d, Nd T θ x d ∧ val T d < θ' → val T d ≤ val T m := by
    intro x
    induction x with
    | cons a b i1 i2 =>
      by_cases h0 : a = oo
      · have e : ∀ d, Nd T θ (cons a b) d ↔ Nd T θ b d := fun d => ⟨fun h => h.elim (fun h => h.2) fun h => absurd h0 h.1, fun h => Or.inl ⟨h0, h⟩⟩
        simp only [e]; exact i2
      · by_cases h1 : θ ≤ val T (cons a b)
        · have e : ∀ d, Nd T θ (cons a b) d ↔ d = cons a b ∨ Nd T θ a d ∨ Nd T θ b d := fun d =>
            ⟨fun h => h.elim (fun h => absurd h.1 h0) fun h => h.2.imp id fun h => h.2, fun h => Or.inr ⟨h0, h.imp id fun h => ⟨h1, h⟩⟩⟩
          refine un (P := fun d => d = cons a b ∧ val T d < θ') (Q := fun d => (Nd T θ a d ∨ Nd T θ b d) ∧ val T d < θ') (fun d => by rw [e]; tauto) ?_ ?_
          · rintro ⟨d, rfl, h⟩; exact ⟨_, ⟨rfl, h⟩, fun d hd => by rw [hd.1]⟩
          · exact un (P := fun d => Nd T θ a d ∧ val T d < θ') (Q := fun d => Nd T θ b d ∧ val T d < θ') (fun d => by tauto) i1 i2
        · have e : ∀ d, Nd T θ (cons a b) d ↔ d = cons a b := fun d => ⟨fun h => h.elim (fun h => absurd h.1 h0) fun h => h.2.resolve_right fun h => h1 h.1, fun h => Or.inr ⟨h0, Or.inl h⟩⟩
          simp only [e]
          rintro ⟨d, rfl, h⟩; exact ⟨_, ⟨rfl, h⟩, fun d hd => by rw [hd.1]⟩
    | ps a b c i1 i2 i3 =>
      refine un (P := fun d => Nd T θ a d ∧ val T d < θ') (Q := fun d => (Nd T θ b d ∨ Nd T θ c d) ∧ val T d < θ') (fun d => ?_) i1 ?_
      · show (Nd T θ a d ∨ Nd T θ b d ∨ Nd T θ c d) ∧ _ ↔ _; tauto
      · exact un (P := fun d => Nd T θ b d ∧ val T d < θ') (Q := fun d => Nd T θ c d ∧ val T d < θ') (fun d => by tauto) i2 i3
    | _ => rintro ⟨d, h, _⟩; exact h.elim
  intro x h
  obtain ⟨m, h1, h2⟩ := key x h
  exact ⟨m, h1, fun d hd hd' => h2 d ⟨hd, hd'⟩⟩

/-! ## Hulls -/
section
variable (hL : Large T)
include hL
/-- Components of an element `≥ κ` of a hull. -/
theorem hull_inv (hκ : κ ≤ T) (h : Lg T n (cons a b)) (h1 : κ ≤ val T (cons a b)) (h2 : val T (cons a b) ∈ H T s (Iio κ)) :
    (∀ c, Cf a c → val T c ∈ H T s (Iio κ) ∧ val T c < s) ∧ val T b ∈ H T s (Iio κ) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h
  obtain ⟨k1, k2⟩ := (H_normal hL hκ (g1.ex hL) (g2.ltT hL g3) g5 h1).1 h2
  exact ⟨(g_cf hL g1).1 k1, k2⟩
theorem hull_b (hκ : κ ≤ T) (h : Lg T n (cons a b)) (h2 : val T (cons a b) ∈ H T s (Iio κ)) : val T b ∈ H T s (Iio κ) := by
  rcases lt_or_ge (val T (cons a b)) κ with h1 | h1
  · exact H_sub hL.one ((C_mem hL (h.1.ex hL) (h.2.1.ltT hL h.2.2.1)).1.trans h1)
  · exact (hull_inv hL hκ h h1 h2).2
theorem cf_hull {X : Set Ordinal.{0}} (h : x.isO) (h1 : val T x ∈ X) : ∀ c, Cf x c → val T c ∈ X := fun c hc => by
  by_cases h0 : x = oo
  · subst h0; exact hc.elim
  · rw [(cf_val h h0).1 hc]; exact h1
/-- Nodes `≥ κ` of elements of `H_s(κ)` have coefficients `< s`. -/
theorem hull_st (hκ : κ ≤ T) : ∀ {x}, Lg T n x → (∀ c, Cf x c → val T c ∈ H T s (Iio κ)) → ∀ {a b}, Nd T κ x (cons a b) → κ ≤ val T (cons a b) → ∀ c, Cf a c → val T c < s
  | cons a' b', h, h1, a, b, h2, h3 => by
    have hx := h1 _ rfl
    have ib := hull_st hκ h.2.1 (cf_hull hL h.2.2.1 (hull_b hL hκ h hx)) (a := a) (b := b)
    rcases h2 with ⟨_, h2⟩ | ⟨h0, h2 | ⟨h4, h2 | h2⟩⟩
    · exact ib h2 h3
    · cases h2; exact fun c hc => ((hull_inv hL hκ h h3 hx).1 c hc).2
    · exact hull_st hκ h.1 (fun c hc => ((hull_inv hL hκ h h4 hx).1 c hc).1) h2 h3
    · exact ib h2 h3
  | ps a' b' c', h, h1, a, b, h2, h3 => by
    rcases h2 with h2 | h2 | h2
    · exact hull_st hκ h.1 (fun c hc => h1 c (Or.inl hc)) h2 h3
    · exact hull_st hκ h.2.1 (cf_hull hL h.2.2.2.2.2.1 (h1 b' (Or.inr (Or.inl rfl)))) h2 h3
    · exact hull_st hκ h.2.2.1 (fun c hc => h1 c (Or.inr (Or.inr hc))) h2 h3
/-- If all nodes below `κ` are below `κ'`, then `H_s(κ)` can be replaced by `H_s(κ')`. -/
theorem hull_in (hκ : κ ≤ T) : ∀ {x}, Lg T n x → (∀ c, Cf x c → val T c ∈ H T s (Iio κ)) → (∀ d, Nd T κ x d → val T d < κ → val T d < κ') → ∀ c, Cf x c → val T c ∈ H T s (Iio κ')
  | cons a b, h, h1, h2, c, hc => by
    obtain rfl : c = cons a b := hc
    have hx := h1 _ rfl
    have toB : (∀ c, Cf b c → val T c ∈ H T s (Iio κ')) → val T b ∈ H T s (Iio κ') := fun h' => by
      by_cases h0 : b = oo
      · subst h0; exact h_zero hL.one
      · exact h' b (cf_self h.2.2.1 h0)
    have ib := fun h' => toB (hull_in hκ h.2.1 (cf_hull hL h.2.2.1 (hull_b hL hκ h hx)) h')
    by_cases h0 : a = oo
    · subst h0
      exact h_C hL.one .zero (ib fun d hd => h2 d (Or.inl ⟨rfl, hd⟩))
    · rcases lt_or_ge (val T (cons a b)) κ with h3 | h3
      · exact H_sub hL.one (h2 _ (Or.inr ⟨h0, Or.inl rfl⟩) h3)
      · have k := (hull_inv hL hκ h h3 hx).1
        have ia := hull_in hκ h.1 (fun c hc => (k c hc).1) fun d hd => h2 d (Or.inr ⟨h0, Or.inr ⟨h3, Or.inl hd⟩⟩)
        exact h_C hL.one ((g_cf hL h.1).2 fun c hc => ⟨ia c hc, (k c hc).2⟩) (ib fun d hd => h2 d (Or.inr ⟨h0, Or.inr ⟨h3, Or.inr hd⟩⟩))
  | ps a b c', h, h1, h2, c, hc => by
    rcases hc with hc | rfl | hc
    · exact hull_in hκ h.1 (fun c hc => h1 c (Or.inl hc)) (fun d hd => h2 d (Or.inl hd)) c hc
    · exact hull_in hκ h.2.1 (cf_hull hL h.2.2.2.2.2.1 (h1 c (Or.inr (Or.inl rfl)))) (fun d hd => h2 d (Or.inr (Or.inl hd))) c (cf_self h.2.2.2.2.2.1 h.2.2.2.2.1)
    · exact hull_in hκ h.2.2.1 (fun c hc => h1 c (Or.inr (Or.inr hc))) (fun d hd => h2 d (Or.inr (Or.inr hd))) c hc
/-! ## Coherence -/
theorem co_cf (h : Lg T n x) : Co T κ (val T x) ↔ ∀ c, Cf x c → val T c ∈ H T (val T c) (Iio κ) := g_cf hL h
theorem coh (h : Lg T n (cons a b)) : ∀ c, Cf a c → val T c ∈ H T (val T c) (Iio (val T (cons a b))) :=
  (co_cf hL h.1).1 (C_mem hL (h.1.ex hL) (h.2.1.ltT hL h.2.2.1)).2.1
theorem lt_arg (h : Lg T n (cons a b)) : val T b < val T (cons a b) := (C_mem hL (h.1.ex hL) (h.2.1.ltT hL h.2.2.1)).1
/-- Coherence at `κ` gives coherence at `κ'` if the nodes below `κ` are below `κ'`. -/
theorem co_in (hκ : κ ≤ T) (h : Lg T n x) (h1 : Co T κ (val T x)) (h2 : ∀ d, Nd T κ x d → val T d < κ → val T d < κ') : Co T κ' (val T x) := by
  refine (co_cf hL h).2 fun c hc => ?_
  have h3 := (co_cf hL h).1 h1 c hc
  obtain ⟨g1, g2, g3⟩ := cf_lg h hc
  exact hull_in hL hκ g1 (cf_hull hL g2 h3) (fun d hd => h2 d ((nd_cf h).2 ⟨c, hc, hd⟩)) c (cf_self g2 g3)
theorem co_st (hκ : κ ≤ T) (h : Lg T n x) (h1 : Co T κ (val T x)) (hc : Cf x c) (h2 : Nd T κ c (cons a b)) (h3 : κ ≤ val T (cons a b)) : ∀ c', Cf a c' → val T c' < val T c := by
  obtain ⟨g1, g2, _⟩ := cf_lg h hc
  exact hull_st hL hκ g1 (cf_hull hL g2 ((co_cf hL h).1 h1 c hc)) h2 h3
theorem Vt.limit (h : Vt T n v) : IsLimit (val T v) := by
  obtain ⟨h, a, b, rfl, h0⟩ := h
  obtain ⟨g1, _, g3⟩ := C_mem hL (h.1.ex hL) (h.2.1.ltT hL h.2.2.1)
  exact ((A.iff.1 (Lv.iff.1 g3).1).1 (h.1.pos hL h0).ne').limit ((Ordinal.zero_le _).trans_lt g1)
theorem val_succ (b : Tt) : val T (cons oo b) = Order.succ (val T b) := C_zero _
end
end ROCF.Single.Ct

import ReflectionOCF.Definition.Reflection
import ReflectionOCF.Foundations.Indescribable

/-!
# Indescribable cardinals satisfy the hypothesis on `K`

`Indescribable.pos`: if `K` is `Π¹_n`-indescribable, then `Pos (n+1) K univ`. With `n = N - 2` this is the hypothesis of the main theorem.

* A family `(l_i, Y_i)_{i<π}` is coded by one class `R` of triples `(i, (l_i, x))`, `x ∈ Y_i` (`posS_iff`). "All members are positive" becomes `Gf n π R`.
* `D`: relations which are first-order definable over all `V_α`, `α` a limit, by one formula. `Pos n κ X` for `κ < α` is of this kind (`posD`).
* `S b n`: relations between classes which are `Π¹_n` resp. `Σ¹_n` over all `V_α`, `α` a limit. `Pos n α X` over `V_α` is `Π¹_n` (`posS`), and so is `Gf n α R` (`GfS`).
  A first-order quantifier `∀ i` in front of a `Π¹_n` formula is replaced by a quantifier over the classes `{i}`.
* `Gf n K R` is therefore reflected to some `κ < K`, which is what `Pos (n+1) K univ` asks for.
-/
noncomputable section
open Ordinal Set
namespace ROCF.Ind
open Own
set_option linter.unusedVariables false

/-! ## Ordinals as sets -/

/-- The von Neumann ordinal. -/
def os (o : Ordinal.{0}) : ZFSet.{0} := ZFSet.range fun x : o.toType => os (tp x)
termination_by o
decreasing_by exact tp_lt x
theorem mem_os {o : Ordinal.{0}} {x : ZFSet.{0}} : x ∈ os o ↔ ∃ a < o, x = os a := by
  rw [os, ZFSet.mem_range]
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨tp y, tp_lt y, rfl⟩
  · rintro ⟨a, h, rfl⟩; obtain ⟨y, rfl⟩ := tp_surj h; exact ⟨y, rfl⟩
theorem rank_os (o : Ordinal.{0}) : (os o).rank = o := by
  induction o using WellFoundedLT.induction with
  | _ o ih =>
  refine le_antisymm (ZFSet.rank_le_iff.2 fun y hy => ?_) (not_lt.1 fun h => ?_)
  · obtain ⟨a, h, rfl⟩ := mem_os.1 hy; rwa [ih a h]
  · have := ZFSet.rank_lt_of_mem (mem_os.2 ⟨_, h, rfl⟩); rw [ih _ h] at this; exact lt_irrefl _ this
theorem os_inj {a b : Ordinal.{0}} : os a = os b ↔ a = b := ⟨fun h => by rw [← rank_os a, h, rank_os], fun h => h ▸ rfl⟩
theorem os_mem {a b : Ordinal.{0}} : os a ∈ os b ↔ a < b :=
  ⟨fun h => by simpa only [rank_os] using ZFSet.rank_lt_of_mem h, fun h => mem_os.2 ⟨a, h, rfl⟩⟩
/-- Being an ordinal, with bounded quantifiers. -/
def Od (x : ZFSet.{0}) : Prop := (∀ y ∈ x, ∀ z ∈ y, z ∈ x) ∧ ∀ y ∈ x, ∀ z ∈ y, ∀ w ∈ z, w ∈ y
theorem od_os (o : Ordinal.{0}) : Od (os o) := by
  constructor
  · intro y hy z hz
    obtain ⟨a, h, rfl⟩ := mem_os.1 hy; obtain ⟨b, h', rfl⟩ := mem_os.1 hz; exact os_mem.2 (h'.trans h)
  · intro y hy z hz w hw
    obtain ⟨a, h, rfl⟩ := mem_os.1 hy; obtain ⟨b, h', rfl⟩ := mem_os.1 hz; obtain ⟨c, h'', rfl⟩ := mem_os.1 hw; exact os_mem.2 (h''.trans h')
theorem Od.eq {x : ZFSet.{0}} (h : Od x) : x = os x.rank := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
  have h1 : ∀ y ∈ x, y = os y.rank := fun y hy => ih y hy ⟨h.2 y hy, fun z hz w hw v hv => h.2 z (h.1 y hy z hz) w hw v hv⟩
  ext y
  rw [mem_os]
  constructor
  · exact fun hy => ⟨_, ZFSet.rank_lt_of_mem hy, h1 y hy⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨y, hy, h2⟩ := ZFSet.lt_rank_iff.1 ha
    rcases h2.lt_or_eq with h3 | h3
    · refine h.1 y hy _ ?_; rw [h1 y hy]; exact os_mem.2 h3
    · rw [h3, ← h1 y hy]; exact hy
theorem od_iff {x : ZFSet.{0}} : Od x ↔ ∃ o, x = os o := ⟨fun h => ⟨_, h.eq⟩, by rintro ⟨o, rfl⟩; exact od_os o⟩
theorem rank_pr {a b : ZFSet.{0}} {α : Ordinal.{0}} (h : IsLimit α) (ha : a.rank < α) (hb : b.rank < α) : (ZFSet.pair a b).rank < α := by
  unfold ZFSet.pair
  rw [ZFSet.rank_pair, ZFSet.rank_singleton, ZFSet.rank_pair]
  exact max_lt (h.succ_lt (h.succ_lt ha)) (h.succ_lt (max_lt (h.succ_lt ha) (h.succ_lt hb)))
theorem nat_lim {α : Ordinal.{0}} (h : IsLimit α) (j : ℕ) : (j : Ordinal.{0}) < α := (nat_lt_omega0 j).trans_le (omega0_le_of_isLimit h)

/-! ## Coding families -/

/-- The triple `(i, (j, x))`. -/
def trp (i : Ordinal.{0}) (j : ℕ) (x : Ordinal.{0}) : ZFSet.{0} := ZFSet.pair (os i) (ZFSet.pair (os j) (os x))
theorem trp_inj {i i' x x' : Ordinal.{0}} {j j' : ℕ} : trp i j x = trp i' j' x' ↔ i = i' ∧ j = j' ∧ x = x' := by
  simp only [trp, ZFSet.pair_inj, os_inj, Nat.cast_inj]
theorem rank_trp {i x α : Ordinal.{0}} {j : ℕ} (h : IsLimit α) (hi : i < α) (hx : x < α) : (trp i j x).rank < α :=
  rank_pr h (by rwa [rank_os]) (rank_pr h (by rw [rank_os]; exact nat_lim h j) (by rwa [rank_os]))
/-- For every `i < π` one of the sets `{x | (i, (j, x)) ∈ R}`, `j ≤ n`, is `j`-positive in `π`. -/
def Gf (n : ℕ) (π : Ordinal.{0}) (R : ZFSet.{0} → Prop) : Prop := ∀ i < π, ∃ j ≤ n, Pos j π {x | R (trp i j x)}
theorem Gf.congr {n : ℕ} {π : Ordinal.{0}} {R R' : ZFSet.{0} → Prop} (h : ∀ i < π, ∀ j x, x < π → R (trp i j x) → R' (trp i j x)) (hG : Gf n π R) : Gf n π R' :=
  fun i hi => let ⟨j, hj, h1⟩ := hG i hi; ⟨j, hj, h1.mono fun x hx hx' => h i hi j x hx' hx⟩
theorem pos_ne {n : ℕ} {π : Ordinal.{0}} {X : Set Ordinal.{0}} (h : Pos n π X) (h0 : 0 < π) : ∃ x ∈ X, x < π :=
  let ⟨x, h1, _, h2⟩ := pos0.1 (h.le (Nat.zero_le n)) 0 h0; ⟨x, h1, h2⟩
/-- The code of a family. -/
def cd (l : Ordinal.{0} → ℕ) (Y : Ordinal.{0} → Set Ordinal.{0}) (z : ZFSet.{0}) : Prop := ∃ i, ∃ x ∈ Y i, z = trp i (l i) x
theorem cd_trp {l : Ordinal.{0} → ℕ} {Y : Ordinal.{0} → Set Ordinal.{0}} {i x : Ordinal.{0}} {j : ℕ} : cd l Y (trp i j x) ↔ j = l i ∧ x ∈ Y i := by
  constructor
  · rintro ⟨i', x', h, h'⟩; obtain ⟨rfl, rfl, rfl⟩ := trp_inj.1 h'; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨i, x, h, rfl⟩
theorem gf_cd {n : ℕ} {π : Ordinal.{0}} (h0 : 0 < π) {l : Ordinal.{0} → ℕ} {Y : Ordinal.{0} → Set Ordinal.{0}} :
    Gf n π (cd l Y) ↔ ∀ i < π, l i ≤ n ∧ Pos (l i) π (Y i) := by
  refine forall₂_congr fun i hi => ⟨?_, fun h => ⟨l i, h.1, h.2.mono fun x hx _ => cd_trp.2 ⟨rfl, hx⟩⟩⟩
  rintro ⟨j, hj, h⟩
  obtain ⟨x, hx, _⟩ := pos_ne h h0
  obtain ⟨rfl, _⟩ := cd_trp.1 hx
  exact ⟨hj, h.mono fun x hx _ => (cd_trp.1 hx).2⟩
/-- The successor clause of `Pos`, with coded families. It suffices to consider codes which are subsets of `V_π`. -/
theorem posS_iff {n : ℕ} {π : Ordinal.{0}} {X : Set Ordinal.{0}} : Pos (n + 1) π X ↔ IsLimit π ∧
    ∀ R ⊆ V π, Gf n π (· ∈ R) → ∃ κ ∈ X, 0 < κ ∧ κ < π ∧ Gf n κ (· ∈ R) := by
  rw [posS]
  refine and_congr_right fun hl => ⟨fun h R _ hG => ?_, fun h l Y hY => ?_⟩
  · choose! l h1 h2 using hG
    obtain ⟨κ, h3, h4, h5, h6⟩ := h l (fun i => {x | trp i (l i) x ∈ R}) fun i hi => ⟨h1 i hi, h2 i hi⟩
    exact ⟨κ, h3, h4, h5, fun i hi => ⟨l i, h6 i hi⟩⟩
  · obtain ⟨κ, h3, h4, h5, h6⟩ := h {z | cd l Y z ∧ z ∈ V π} (fun z hz => hz.2)
      (((gf_cd hl.pos).2 hY).congr fun i hi j x hx hR => ⟨hR, rank_trp hl hi hx⟩)
    exact ⟨κ, h3, h4, h5, (gf_cd h4).1 (h6.congr fun _ _ _ _ _ h => h.1)⟩
/-- The same with sets as codes. -/
theorem posS_iff' {n : ℕ} {π α : Ordinal.{0}} (hα : π < α) {X : Set Ordinal.{0}} : Pos (n + 1) π X ↔ IsLimit π ∧
    ∀ w ∈ V α, Gf n π (· ∈ w) → ∃ κ ∈ X, 0 < κ ∧ κ < π ∧ Gf n κ (· ∈ w) := by
  rw [posS_iff]
  refine and_congr_right fun hl => ⟨fun h w _ hG => ?_, fun h R _ hG => ?_⟩
  · obtain ⟨κ, h3, h4, h5, h6⟩ := h {z | z ∈ w ∧ z ∈ V π} (fun z hz => hz.2) (hG.congr fun i hi j x hx hR => ⟨hR, rank_trp hl hi hx⟩)
    exact ⟨κ, h3, h4, h5, h6.congr fun _ _ _ _ _ h => h.1⟩
  · have hm : ∀ i < π, ∀ (j : ℕ) (x), x < π → (trp i j x ∈ ZFSet.sep (· ∈ R) ((os π).prod ((os π).prod (os π))) ↔ trp i j x ∈ R) := fun i hi j x hx => by
      rw [ZFSet.mem_sep]
      exact and_iff_right (ZFSet.pair_mem_prod.2 ⟨os_mem.2 hi, ZFSet.pair_mem_prod.2 ⟨os_mem.2 (nat_lim hl j), os_mem.2 hx⟩⟩)
    obtain ⟨κ, h3, h4, h5, h6⟩ := h (ZFSet.sep (· ∈ R) ((os π).prod ((os π).prod (os π)))) (by
      refine lt_of_le_of_lt (ZFSet.rank_le_iff.2 fun z hz => ?_) hα
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.1 (ZFSet.mem_sep.1 hz).1
      obtain ⟨c, hc, d, hd, rfl⟩ := ZFSet.mem_prod.1 hb
      have g : ∀ {y}, y ∈ os π → y.rank < π := fun hy => by simpa only [rank_os] using ZFSet.rank_lt_of_mem hy
      exact rank_pr hl (g ha) (rank_pr hl (g hc) (g hd))) (hG.congr fun i hi j x hx hR => (hm i hi j x hx).2 hR)
    exact ⟨κ, h3, h4, h5, h6.congr fun i hi j x hx h => (hm i (hi.trans h5) j x (hx.trans h5)).1 h⟩

/-! ## First-order definable relations -/

section fo
variable {k k' m m' : ℕ}
/-- Renaming of variables. -/
def rn {k k' : ℕ} (ρ : Fin k → Fin k') : {m m' : ℕ} → (Fin m → Fin m') → Fm k m → Fm k' m'
  | _, _, σ, .mem i j => .mem (σ i) (σ j)
  | _, _, σ, .eq i j => .eq (σ i) (σ j)
  | _, _, σ, .cls i X => .cls (σ i) (ρ X)
  | _, _, σ, .neg φ => .neg (rn ρ σ φ)
  | _, _, σ, .and φ ψ => .and (rn ρ σ φ) (rn ρ σ ψ)
  | _, _, σ, .all φ => .all (rn ρ (Fin.cons 0 (Fin.succ ∘ σ) : Fin _ → Fin _) φ)
theorem cons_lift {A : Type*} (x : A) (e : Fin m' → A) (σ : Fin m → Fin m') :
    (Fin.cons x e : Fin _ → A) ∘ (Fin.cons 0 (Fin.succ ∘ σ) : Fin _ → Fin _) = Fin.cons x (e ∘ σ) := by
  funext i; refine Fin.cases rfl (fun i => rfl) i
theorem sat_rn (ρ : Fin k → Fin k') (α : Ordinal.{0}) (E : Fin k' → Set ZFSet.{0}) (φ : Fm k m) :
    ∀ {m'} (σ : Fin m → Fin m') (e : Fin m' → ZFSet.{0}), (rn ρ σ φ).Sat α E e ↔ φ.Sat α (E ∘ ρ) (e ∘ σ) := by
  induction φ with
  | mem i j => exact fun _ _ => Iff.rfl
  | eq i j => exact fun _ _ => Iff.rfl
  | cls i X => exact fun _ _ => Iff.rfl
  | neg φ ih => exact fun σ e => not_congr (ih σ e)
  | and φ ψ h1 h2 => exact fun σ e => and_congr (h1 σ e) (h2 σ e)
  | all φ ih => exact fun σ e => forall₂_congr fun x _ => by rw [ih, cons_lift]

/-- Relations between classes and sets. -/
abbrev Rl (k m : ℕ) := Ordinal.{0} → (Fin k → Set ZFSet.{0}) → (Fin m → ZFSet.{0}) → Prop
/-- `P` is first-order definable over all `V_α`, `α` a limit, by one formula. -/
def D (P : Rl k m) : Prop := ∃ φ : Fm k m, ∀ α, IsLimit α → ∀ E e, (∀ i, e i ∈ V α) → (φ.Sat α E e ↔ P α E e)
/-- `u` is a variable. -/
def Vr (u : (Fin m → ZFSet.{0}) → ZFSet.{0}) : Prop := ∃ i, ∀ e, u e = e i
variable {P Q : Rl k m} {u v w : (Fin m → ZFSet.{0}) → ZFSet.{0}}
theorem D.congr (h : D Q) (h' : ∀ α, IsLimit α → ∀ E e, (∀ i, e i ∈ V α) → (P α E e ↔ Q α E e)) : D P :=
  let ⟨φ, h1⟩ := h; ⟨φ, fun α hα E e he => (h1 α hα E e he).trans (h' α hα E e he).symm⟩
theorem D.neg (h : D P) : D fun α E e => ¬ P α E e := let ⟨φ, h1⟩ := h; ⟨.neg φ, fun α hα E e he => not_congr (h1 α hα E e he)⟩
theorem D.and (h : D P) (h' : D Q) : D fun α E e => P α E e ∧ Q α E e :=
  let ⟨φ, h1⟩ := h; let ⟨ψ, h2⟩ := h'; ⟨.and φ ψ, fun α hα E e he => and_congr (h1 α hα E e he) (h2 α hα E e he)⟩
theorem D.or (h : D P) (h' : D Q) : D fun α E e => P α E e ∨ Q α E e := (h.neg.and h'.neg).neg.congr fun _ _ _ _ _ => by tauto
theorem D.imp (h : D P) (h' : D Q) : D fun α E e => P α E e → Q α E e := (h.neg.or h').congr fun _ _ _ _ _ => by tauto
theorem D.iff (h : D P) (h' : D Q) : D fun α E e => P α E e ↔ Q α E e := ((h.imp h').and (h'.imp h)).congr fun _ _ _ _ _ => by tauto
theorem D.all {P : Ordinal.{0} → (Fin k → Set ZFSet.{0}) → (Fin m → ZFSet.{0}) → ZFSet.{0} → Prop} (h : D fun α E (e : Fin (m + 1) → ZFSet.{0}) => P α E (Fin.tail e) (e 0)) :
    D fun α E e => ∀ x ∈ V α, P α E e x := by
  obtain ⟨φ, h1⟩ := h
  refine ⟨.all φ, fun α hα E e he => forall₂_congr fun x hx => (h1 α hα E (Fin.cons x e) (Fin.cases hx he)).trans ?_⟩
  simp only [Fin.tail_cons, Fin.cons_zero]
theorem D.ex {P : Ordinal.{0} → (Fin k → Set ZFSet.{0}) → (Fin m → ZFSet.{0}) → ZFSet.{0} → Prop} (h : D fun α E (e : Fin (m + 1) → ZFSet.{0}) => P α E (Fin.tail e) (e 0)) :
    D fun α E e => ∃ x ∈ V α, P α E e x :=
  (D.all (P := fun α E e x => ¬ P α E e x) h.neg).neg.congr fun _ _ _ _ _ => by push_neg; rfl
theorem D.mem (hu : Vr u) (hv : Vr v) : D (k := k) fun α E e => u e ∈ v e :=
  let ⟨i, hi⟩ := hu; let ⟨j, hj⟩ := hv; ⟨.mem i j, fun α _ E e _ => by dsimp only; rw [hi, hj]; rfl⟩
theorem D.eq (hu : Vr u) (hv : Vr v) : D (k := k) fun α E e => u e = v e :=
  let ⟨i, hi⟩ := hu; let ⟨j, hj⟩ := hv; ⟨.eq i j, fun α _ E e _ => by dsimp only; rw [hi, hj]; rfl⟩
theorem D.cls (hu : Vr u) (X : Fin k) : D fun α E e => u e ∈ E X := let ⟨i, hi⟩ := hu; ⟨.cls i X, fun α _ E e _ => by dsimp only; rw [hi]; rfl⟩
theorem D.triv : D (k := k) (m := m) fun _ _ _ => True :=
  ⟨.all (.eq 0 0), fun _ _ _ _ _ => iff_true_intro fun _ _ => rfl⟩
theorem mem_V {α : Ordinal.{0}} {x y : ZFSet.{0}} (h : x ∈ y) (hy : y ∈ V α) : x ∈ V α := (ZFSet.rank_lt_of_mem h).trans hy
theorem Vr.V (hu : Vr u) {α : Ordinal.{0}} {e : Fin m → ZFSet.{0}} (he : ∀ i, e i ∈ V α) : u e ∈ V α := let ⟨i, hi⟩ := hu; hi e ▸ he i
theorem Vr.wk (hu : Vr u) : Vr fun e : Fin (m + 1) → ZFSet.{0} => u (Fin.tail e) := let ⟨i, hi⟩ := hu; ⟨i.succ, fun e => hi _⟩
theorem D.ball {P : Ordinal.{0} → (Fin k → Set ZFSet.{0}) → (Fin m → ZFSet.{0}) → ZFSet.{0} → Prop} (hu : Vr u)
    (h : D fun α E (e : Fin (m + 1) → ZFSet.{0}) => P α E (Fin.tail e) (e 0)) : D fun α E e => ∀ x ∈ u e, P α E e x :=
  (D.all (P := fun α E e x => x ∈ u e → P α E e x) ((D.mem ⟨0, fun _ => rfl⟩ hu.wk).imp h)).congr fun _ _ _ e he =>
    ⟨fun h x _ hx => h x hx, fun h x hx => h x (mem_V hx (hu.V he)) hx⟩
theorem D.bex {P : Ordinal.{0} → (Fin k → Set ZFSet.{0}) → (Fin m → ZFSet.{0}) → ZFSet.{0} → Prop} (hu : Vr u)
    (h : D fun α E (e : Fin (m + 1) → ZFSet.{0}) => P α E (Fin.tail e) (e 0)) : D fun α E e => ∃ x ∈ u e, P α E e x :=
  (D.ball (P := fun α E e x => ¬ P α E e x) hu h.neg).neg.congr fun _ _ _ _ _ => by push_neg; rfl
/-- Substitution of variables. -/
theorem D.sub {P : Rl k m} (h : D P) (ρ : Fin k → Fin k') (σ : Fin m → Fin m') : D fun α (E : Fin k' → Set ZFSet.{0}) (e : Fin m' → ZFSet.{0}) => P α (E ∘ ρ) (e ∘ σ) :=
  let ⟨φ, h1⟩ := h; ⟨rn ρ σ φ, fun α hα E e he => (sat_rn ρ α E φ σ e).trans (h1 α hα _ _ fun i => he _)⟩
theorem D.exle {P : ℕ → Rl k m} : ∀ n : ℕ, (∀ j ≤ n, D (P j)) → D fun α E e => ∃ j ≤ n, P j α E e
  | 0, h => (h 0 le_rfl).congr fun _ _ _ _ _ => by simp only [Nat.le_zero, exists_eq_left]
  | n + 1, h => ((D.exle n fun j hj => h j (hj.trans n.le_succ)).or (h (n + 1) le_rfl)).congr fun _ _ _ _ _ => by
    simp only [Nat.le_succ_iff, or_and_right, exists_or, exists_eq_left]

/-- closes goals `Vr (fun e => tail (tail e) i)` -/
macro "vr" : tactic => `(tactic| exact ⟨_, fun _ => rfl⟩)
theorem Vr.elim (hu : Vr u) : ∃ i, u = fun e => e i := let ⟨i, hi⟩ := hu; ⟨i, funext hi⟩

theorem D.od (hu : Vr u) : D (k := k) fun α E e => Od (u e) := by
  obtain ⟨i, rfl⟩ := hu.elim
  exact (D.ball (by vr) (D.ball (by vr) (D.mem (by vr) (by vr)))).and
    (D.ball (by vr) (D.ball (by vr) (D.ball (by vr) (D.mem (by vr) (by vr)))))
/-- `u = {v, w}` -/
theorem D.up (hu : Vr u) (hv : Vr v) (hw : Vr w) : D (k := k) fun α E e => u e = {v e, w e} := by
  obtain ⟨i, rfl⟩ := hu.elim; obtain ⟨j, rfl⟩ := hv.elim; obtain ⟨l, rfl⟩ := hw.elim
  refine (D.all (P := fun α E e x => x ∈ e i ↔ (x = e j ∨ x = e l))
    ((D.mem (by vr) (by vr)).iff ((D.eq (by vr) (by vr)).or (D.eq (by vr) (by vr))))).congr fun α _ E e he => ?_
  constructor
  · intro h x _; dsimp only at h; rw [h, ZFSet.mem_pair]
  · intro h; ext x; rw [ZFSet.mem_pair]
    refine ⟨fun hx => (h x (mem_V hx (he i))).1 hx, fun hx => (h x ?_).2 hx⟩
    rcases hx with rfl | rfl <;> exact he _
/-- `u = (v, w)` -/
theorem D.pr (hu : Vr u) (hv : Vr v) (hw : Vr w) : D (k := k) fun α E e => u e = ZFSet.pair (v e) (w e) := by
  obtain ⟨i, rfl⟩ := hu.elim; obtain ⟨j, rfl⟩ := hv.elim; obtain ⟨l, rfl⟩ := hw.elim
  refine (D.ex (P := fun α E e s => ∃ t ∈ V α, s = {e j, e j} ∧ t = {e j, e l} ∧ e i = {s, t})
    (D.ex (P := fun α E e t => e 0 = {Fin.tail e j, Fin.tail e j} ∧ t = {Fin.tail e j, Fin.tail e l} ∧ Fin.tail e i = {e 0, t})
      ((D.up (by vr) (by vr) (by vr)).and ((D.up (by vr) (by vr) (by vr)).and (D.up (by vr) (by vr) (by vr)))))).congr fun α hα E e he => ?_
  constructor
  · intro h
    refine ⟨{e j, e j}, ?_, {e j, e l}, ?_, rfl, rfl, ?_⟩
    · show ZFSet.rank _ < α; rw [ZFSet.rank_pair]; exact max_lt (hα.succ_lt (he j)) (hα.succ_lt (he j))
    · show ZFSet.rank _ < α; rw [ZFSet.rank_pair]; exact max_lt (hα.succ_lt (he j)) (hα.succ_lt (he l))
    · rw [ZFSet.pair_eq_singleton]; exact h
  · rintro ⟨s, _, t, _, rfl, rfl, h⟩; rw [ZFSet.pair_eq_singleton] at h; exact h
/-- `u` is the number `j` -/
theorem D.num : ∀ (j : ℕ) {m : ℕ} {u : (Fin m → ZFSet.{0}) → ZFSet.{0}}, Vr u → D (k := k) fun α E e => u e = os j
  | 0, m, u, hu => by
    obtain ⟨i, rfl⟩ := hu.elim
    refine (D.ball (u := fun e => e i) (P := fun _ _ _ _ => False) (by vr) (D.triv.neg.congr fun _ _ _ _ _ => by tauto)).congr fun α _ E e he => ?_
    constructor
    · intro h x hx; dsimp only at h; rw [h, mem_os] at hx; obtain ⟨a, ha, _⟩ := hx
      rw [Nat.cast_zero] at ha; exact absurd ha (Ordinal.not_lt_zero a)
    · intro h; ext x
      refine ⟨fun hx => (h x hx).elim, fun hx => ?_⟩
      obtain ⟨a, ha, _⟩ := mem_os.1 hx; rw [Nat.cast_zero] at ha; exact absurd ha (Ordinal.not_lt_zero a)
  | j + 1, m, u, hu => by
    obtain ⟨i, rfl⟩ := hu.elim
    have key : ∀ x : ZFSet.{0}, x ∈ os ((j + 1 : ℕ) : Ordinal.{0}) ↔ x ∈ os j ∨ x = os j := fun x => by
      rw [mem_os, mem_os, Nat.cast_succ]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rcases (Order.lt_succ_iff.1 ha).lt_or_eq with h | rfl
        exacts [Or.inl ⟨a, h, rfl⟩, Or.inr rfl]
      · rintro (⟨a, ha, rfl⟩ | rfl)
        exacts [⟨a, ha.trans (Order.lt_succ _), rfl⟩, ⟨_, Order.lt_succ _, rfl⟩]
    refine (D.ex (P := fun α E e z => z = os j ∧ ∀ x ∈ V α, (x ∈ e i ↔ (x ∈ z ∨ x = z)))
      ((D.num j (by vr)).and (D.all (P := fun α E e x => x ∈ Fin.tail e i ↔ (x ∈ e 0 ∨ x = e 0))
        ((D.mem (by vr) (by vr)).iff ((D.mem (by vr) (by vr)).or (D.eq (by vr) (by vr))))))).congr fun α hα E e he => ?_
    have hj : os j ∈ V α := by show ZFSet.rank _ < α; rw [rank_os]; exact nat_lim hα j
    constructor
    · intro h; dsimp only at h
      exact ⟨os j, hj, rfl, fun x _ => by rw [h]; exact key x⟩
    · rintro ⟨_, _, rfl, h⟩; ext x; rw [key]
      refine ⟨fun hx => (h x (mem_V hx (he i))).1 hx, fun hx => (h x ?_).2 hx⟩
      rcases hx with hx | rfl
      exacts [mem_V hx hj, hj]

/-! ## Positivity below `α` is first-order over `V_α` -/

/-- Families of classes. -/
abbrev Cs (k m : ℕ) := Ordinal.{0} → (Fin k → Set ZFSet.{0}) → (Fin m → ZFSet.{0}) → ZFSet.{0} → Prop
/-- `x ∈ C(e)` is definable. -/
def DC (C : Cs k m) : Prop := D fun α E (e : Fin (m + 1) → ZFSet.{0}) => C α E (Fin.tail e) (e 0)
theorem DC.app {C : Cs k m} (h : DC C) (σ : Fin m → Fin m') {u : (Fin m' → ZFSet.{0}) → ZFSet.{0}} (hu : Vr u) : D fun α E e => C α E (e ∘ σ) (u e) := by
  obtain ⟨i, rfl⟩ := hu.elim
  exact D.sub h id (Fin.cons i σ : Fin (m + 1) → Fin m')
theorem DC.wk {C : Cs k m} (h : DC C) (σ : Fin m → Fin m') : DC fun α E (e : Fin m' → ZFSet.{0}) => C α E (e ∘ σ) :=
  h.app (Fin.succ ∘ σ) ⟨0, fun _ => rfl⟩
/-- The member `(i, j)` of a coded family. -/
theorem DC.sec {R : Cs k m} (h : DC R) (hu : Vr u) (j : ℕ) : DC fun α E e x => R α E e (ZFSet.pair (u e) (ZFSet.pair (os j) x)) := by
  obtain ⟨i, rfl⟩ := hu.elim
  unfold DC
  refine (D.ex (P := fun α E e t => ∃ q ∈ V α, ∃ p ∈ V α, t = os j ∧ q = ZFSet.pair t (e 0) ∧ p = ZFSet.pair (Fin.tail e i) q ∧ R α E (Fin.tail e) p)
    (D.ex (P := fun α E e q => ∃ p ∈ V α, e 0 = os j ∧ q = ZFSet.pair (e 0) (Fin.tail e 0) ∧ p = ZFSet.pair (Fin.tail (Fin.tail e) i) q ∧ R α E (Fin.tail (Fin.tail e)) p)
      (D.ex (P := fun α E e p => Fin.tail e 0 = os j ∧ e 0 = ZFSet.pair (Fin.tail e 0) (Fin.tail (Fin.tail e) 0) ∧
          p = ZFSet.pair (Fin.tail (Fin.tail (Fin.tail e)) i) (e 0) ∧ R α E (Fin.tail (Fin.tail (Fin.tail e))) p)
        ((D.num j (by vr)).and ((D.pr (by vr) (by vr) (by vr)).and ((D.pr (by vr) (by vr) (by vr)).and
          (h.app (fun i => i.succ.succ.succ.succ) (by vr)))))))).congr fun α hα E e he => ?_
  have hj : os j ∈ V α := by show ZFSet.rank _ < α; rw [rank_os]; exact nat_lim hα j
  constructor
  · intro h
    exact ⟨_, hj, _, rank_pr hα hj (he 0), _, rank_pr hα (he i.succ) (rank_pr hα hj (he 0)), rfl, rfl, rfl, h⟩
  · rintro ⟨_, _, _, _, _, _, rfl, rfl, rfl, h⟩; exact h

/-- The statement of `posD`. -/
def PD (n : ℕ) : Prop := ∀ {k m : ℕ} {C : Cs k m} {u : (Fin m → ZFSet.{0}) → ZFSet.{0}}, DC C → Vr u →
  D fun α E e => Od (u e) ∧ Pos n (u e).rank {o | C α E e (os o)}
theorem GfD {n : ℕ} (hn : ∀ j ≤ n, PD j) {R : Cs k m} (hR : DC R) (hu : Vr u) : D fun α E e => Od (u e) ∧ Gf n (u e).rank (R α E e) := by
  obtain ⟨l, rfl⟩ := hu.elim
  refine ((D.od (u := fun e => e l) (by vr)).and (D.ball (u := fun e => e l) (P := fun α E e i => ∃ j ≤ n, Od (e l) ∧ Pos j (e l).rank {o | R α E e (ZFSet.pair i (ZFSet.pair (os j) (os o)))}) (by vr)
    (D.exle n fun j hj => hn j hj ((hR.wk Fin.succ).sec (u := fun e => e 0) (by vr) j) (by vr)))).congr fun α hα E e he => ?_
  refine and_congr_right fun ho => ?_
  obtain ⟨π, hπ⟩ := od_iff.1 ho
  dsimp only at hπ ⊢
  rw [hπ, rank_os]
  constructor
  · intro h i hi
    obtain ⟨a, ha, rfl⟩ := mem_os.1 hi
    obtain ⟨j, hj, h1⟩ := h a ha; exact ⟨j, hj, od_os _, h1⟩
  · intro h i hi
    obtain ⟨j, hj, _, h1⟩ := h (os i) (os_mem.2 hi); exact ⟨j, hj, h1⟩
theorem lim_iff {π : Ordinal.{0}} : IsLimit π ↔ 0 < π ∧ ∀ a < π, ∃ b < π, a < b :=
  ⟨fun h => ⟨h.pos, fun a ha => ⟨_, h.succ_lt ha, Order.lt_succ a⟩⟩, fun h => isLimit_iff.2 ⟨h.1.ne', Order.isSuccPrelimit_of_succ_lt fun a ha =>
    let ⟨b, h1, h2⟩ := h.2 a ha; (Order.succ_le_of_lt h2).trans_lt h1⟩⟩
theorem posD (n : ℕ) : PD n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k m C u hC hu
  obtain ⟨l, rfl⟩ := hu.elim
  cases n with
  | zero =>
    refine ((D.od (u := fun e => e l) (by vr)).and (D.ball (u := fun e => e l) (P := fun α E e a => ∃ y ∈ e l, C α E e y ∧ a ∈ y) (by vr)
      (D.bex (u := fun e => Fin.tail e l) (P := fun α E e y => C α E (Fin.tail e) y ∧ e 0 ∈ y) (by vr)
        ((hC.app (fun i => i.succ.succ) (by vr)).and (D.mem (by vr) (by vr)))))).congr fun α hα E e he => ?_
    refine and_congr_right fun ho => ?_
    obtain ⟨π, hπ⟩ := od_iff.1 ho
    dsimp only at hπ ⊢
    rw [hπ, rank_os, pos0]
    constructor
    · intro h i hi
      obtain ⟨a, ha, rfl⟩ := mem_os.1 hi
      obtain ⟨κ, h1, h2, h3⟩ := h a ha; exact ⟨os κ, os_mem.2 h3, h1, os_mem.2 h2⟩
    · intro h a ha
      obtain ⟨y, h1, h2, h3⟩ := h (os a) (os_mem.2 ha)
      obtain ⟨κ, h4, rfl⟩ := mem_os.1 h1; exact ⟨κ, h2, os_mem.1 h3, h4⟩
  | succ n =>
    have hw : ∀ {m : ℕ}, DC (k := k) (m := m + 1) fun α E e x => x ∈ e 0 := D.mem (by vr) (by vr)
    have hw' : ∀ {m : ℕ}, DC (k := k) (m := m + 2) fun α E e x => x ∈ Fin.tail e 0 := D.mem (by vr) (by vr)
    have ih' : ∀ j ≤ n, PD j := fun j hj => ih j (Nat.lt_succ_of_le hj)
    refine ((D.od (u := fun e => e l) (by vr)).and (((D.bex (u := fun e => e l) (P := fun _ _ _ _ => True) (by vr) D.triv).and
        (D.ball (u := fun e => e l) (P := fun α E e a => ∃ b ∈ e l, a ∈ b) (by vr) (D.bex (u := fun e => Fin.tail e l) (P := fun α E e b => e 0 ∈ b) (by vr) (D.mem (by vr) (by vr))))).and
      (D.all (P := fun α E e w => (Od (e l) ∧ Gf n (e l).rank (· ∈ w)) → ∃ y ∈ e l, C α E e y ∧ (∃ z ∈ y, True) ∧ Od y ∧ Gf n y.rank (· ∈ w))
        ((GfD (u := fun e => Fin.tail e l) ih' hw (by vr)).imp
          (D.bex (u := fun e => Fin.tail e l) (P := fun α E e y => C α E (Fin.tail e) y ∧ (∃ z ∈ y, True) ∧ Od y ∧ Gf n y.rank (· ∈ e 0)) (by vr)
            ((hC.app (fun i => i.succ.succ) (by vr)).and ((D.bex (u := fun e => e 0) (P := fun _ _ _ _ => True) (by vr) D.triv).and
              (GfD (u := fun e => e 0) ih' hw' (by vr))))))))).congr fun α hα E e he => ?_
    refine and_congr_right fun ho => ?_
    obtain ⟨π, hπ⟩ := od_iff.1 ho
    have hπα : π < α := by have := he l; rw [show e l = os π from hπ] at this; simpa only [V, mem_setOf_eq, rank_os] using this
    dsimp only at hπ ⊢
    rw [hπ, rank_os, posS_iff' hπα]
    have ne : ∀ {κ : Ordinal.{0}}, (∃ z ∈ os κ, True) ↔ 0 < κ := fun {κ} =>
      ⟨fun ⟨z, h, _⟩ => let ⟨a, ha, _⟩ := mem_os.1 h; (Ordinal.zero_le a).trans_lt ha, fun h => ⟨os 0, os_mem.2 h, trivial⟩⟩
    refine and_congr ?_ (forall₂_congr fun w _ => imp_congr (and_iff_right (od_os π)).symm ?_)
    · rw [lim_iff, ne]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h x hx; obtain ⟨a, ha, rfl⟩ := mem_os.1 hx; obtain ⟨b, h1, h2⟩ := h a ha; exact ⟨os b, os_mem.2 h1, os_mem.2 h2⟩
      · intro h a ha; obtain ⟨y, h1, h2⟩ := h _ (os_mem.2 ha); obtain ⟨b, h3, rfl⟩ := mem_os.1 h1; exact ⟨b, h3, os_mem.1 h2⟩
    · constructor
      · rintro ⟨κ, h1, h2, h3, h4⟩; exact ⟨os κ, os_mem.2 h3, h1, ne.2 h2, od_os κ, by rwa [rank_os]⟩
      · rintro ⟨y, h1, h2, h3, _, h4⟩; obtain ⟨κ, h5, rfl⟩ := mem_os.1 h1; exact ⟨κ, h2, ne.1 h3, h5, by rwa [rank_os] at h4⟩
end fo

/-! ## `Π¹_n` and `Σ¹_n` relations between classes -/

section so
variable {k k' n : ℕ} {b : Bool}
theorem sat_fo {φ : Fm k 0} {α : Ordinal.{0}} {E : Fin k → Set ZFSet.{0}} : (SO.fo (b := b) φ).Sat α E ↔ φ.Sat α E Fin.elim0 := by cases b <;> rfl
theorem sat_step {φ : SO (!b) n k} {α : Ordinal.{0}} {E : Fin k → Set ZFSet.{0}} : (SO.step φ).Sat α E ↔ φ.Sat α E := by cases b <;> rfl
/-- Conjunctions can be brought into prenex form. -/
theorem merge : ∀ {b : Bool} {n k₁ k₂ k : ℕ} (φ : SO b n k₁) (ψ : SO b n k₂) (ρ₁ : Fin k₁ → Fin k) (ρ₂ : Fin k₂ → Fin k),
    ∃ χ : SO b n k, ∀ α E, χ.Sat α E ↔ φ.Sat α (E ∘ ρ₁) ∧ ψ.Sat α (E ∘ ρ₂)
  | _, _, _, _, _, .fo φ, .fo ψ, ρ₁, ρ₂ => ⟨.fo (.and (rn ρ₁ id φ) (rn ρ₂ id ψ)), fun α E => by
      simp only [SO.Sat, Fm.Sat, sat_rn]; rfl⟩
  | true, _, _, _, _, .quant φ, ψ, ρ₁, ρ₂ => by
      obtain ⟨χ, h⟩ := merge φ ψ (Fin.cons 0 (Fin.succ ∘ ρ₁)) (Fin.succ ∘ ρ₂)
      refine ⟨.quant χ, fun α E => ?_⟩
      simp only [SO.Sat, h, cons_lift]
      exact ⟨fun g => ⟨fun X hX => (g X hX).1, (g ∅ (empty_subset _)).2⟩, fun g X hX => ⟨g.1 X hX, g.2⟩⟩
  | false, _, _, _, _, .quant φ, ψ, ρ₁, ρ₂ => by
      obtain ⟨χ, h⟩ := merge φ ψ (Fin.cons 0 (Fin.succ ∘ ρ₁)) (Fin.succ ∘ ρ₂)
      refine ⟨.quant χ, fun α E => ?_⟩
      simp only [SO.Sat, h, cons_lift]
      exact ⟨fun ⟨X, hX, g⟩ => ⟨⟨X, hX, g.1⟩, g.2⟩, fun ⟨⟨X, hX, g⟩, g'⟩ => ⟨X, hX, g, g'⟩⟩
  | true, _, _, _, _, .step φ, .quant ψ, ρ₁, ρ₂ => by
      obtain ⟨χ, h⟩ := merge (.step φ) ψ (Fin.succ ∘ ρ₁) (Fin.cons 0 (Fin.succ ∘ ρ₂))
      refine ⟨.quant χ, fun α E => ?_⟩
      simp only [SO.Sat, h, cons_lift]
      exact ⟨fun g => ⟨(g ∅ (empty_subset _)).1, fun X hX => (g X hX).2⟩, fun g X hX => ⟨g.1, g.2 X hX⟩⟩
  | false, _, _, _, _, .step φ, .quant ψ, ρ₁, ρ₂ => by
      obtain ⟨χ, h⟩ := merge (.step φ) ψ (Fin.succ ∘ ρ₁) (Fin.cons 0 (Fin.succ ∘ ρ₂))
      refine ⟨.quant χ, fun α E => ?_⟩
      simp only [SO.Sat, h, cons_lift]
      exact ⟨fun ⟨X, hX, g⟩ => ⟨g.1, X, hX, g.2⟩, fun ⟨g, X, hX, g'⟩ => ⟨X, hX, g, g'⟩⟩
  | _, _, _, _, _, .step φ, .step ψ, ρ₁, ρ₂ => by
      obtain ⟨χ, h⟩ := merge φ ψ ρ₁ ρ₂
      exact ⟨.step χ, fun α E => by simp only [SO.Sat, h]⟩
termination_by _ _ _ _ _ φ ψ => sizeOf φ + sizeOf ψ
theorem neg_ex : ∀ {b : Bool} {n k : ℕ} (φ : SO b n k), ∃ χ : SO (!b) n k, ∀ α E, χ.Sat α E ↔ ¬ φ.Sat α E
  | _, _, _, .fo φ => ⟨.fo (.neg φ), fun _ _ => sat_fo.trans (not_congr sat_fo.symm)⟩
  | true, _, _, .quant φ => let ⟨χ, h⟩ := neg_ex φ; ⟨.quant (b := false) χ, fun α E => by simp only [SO.Sat, h]; push_neg; rfl⟩
  | false, _, _, .quant φ => let ⟨χ, h⟩ := neg_ex φ; ⟨.quant (b := true) χ, fun α E => by simp only [SO.Sat, h]; push_neg; rfl⟩
  | _, _, _, .step φ => let ⟨χ, h⟩ := neg_ex φ; ⟨.step χ, fun α E => by simp only [SO.Sat, h]⟩
theorem up_ex : ∀ {b : Bool} {n k : ℕ} (φ : SO b n k), ∃ χ : SO b (n + 1) k, ∀ α E, χ.Sat α E ↔ φ.Sat α E
  | _, _, _, .fo φ => ⟨.step (.fo φ), fun _ _ => sat_step.trans (sat_fo.trans sat_fo.symm)⟩
  | true, _, _, .quant φ => let ⟨χ, h⟩ := up_ex φ; ⟨.quant χ, fun α E => by simp only [SO.Sat, h]⟩
  | false, _, _, .quant φ => let ⟨χ, h⟩ := up_ex φ; ⟨.quant χ, fun α E => by simp only [SO.Sat, h]⟩
  | _, _, _, .step φ => let ⟨χ, h⟩ := up_ex φ; ⟨.step χ, fun α E => by simp only [SO.Sat, h]⟩

/-- `P` is `Π¹_n` (for `b = true`) resp. `Σ¹_n` over all `V_α`, `α` a limit, by one formula. -/
def S (b : Bool) (n : ℕ) {k : ℕ} (P : Ordinal.{0} → (Fin k → Set ZFSet.{0}) → Prop) : Prop := ∃ φ : SO b n k, ∀ α, IsLimit α → ∀ E, φ.Sat α E ↔ P α E
variable {P Q : Ordinal.{0} → (Fin k → Set ZFSet.{0}) → Prop}
theorem S.congr (h : S b n Q) (h' : ∀ α, IsLimit α → ∀ E, (P α E ↔ Q α E)) : S b n P :=
  let ⟨φ, h1⟩ := h; ⟨φ, fun α hα E => (h1 α hα E).trans (h' α hα E).symm⟩
theorem S.neg (h : S b n P) : S (!b) n fun α E => ¬ P α E :=
  let ⟨φ, h1⟩ := h; let ⟨χ, h2⟩ := neg_ex φ; ⟨χ, fun α hα E => (h2 α E).trans (not_congr (h1 α hα E))⟩
theorem S.and (h : S b n P) (h' : S b n Q) : S b n fun α E => P α E ∧ Q α E :=
  let ⟨φ, h1⟩ := h; let ⟨ψ, h2⟩ := h'; let ⟨χ, h3⟩ := merge φ ψ id id; ⟨χ, fun α hα E => (h3 α E).trans (and_congr (h1 α hα E) (h2 α hα E))⟩
theorem S.or (h : S b n P) (h' : S b n Q) : S b n fun α E => P α E ∨ Q α E := by
  have := (h.neg.and h'.neg).neg
  rw [Bool.not_not] at this
  exact this.congr fun _ _ _ => by tauto
theorem S.up (h : S b n P) : S b (n + 1) P := let ⟨φ, h1⟩ := h; let ⟨χ, h2⟩ := up_ex φ; ⟨χ, fun α hα E => (h2 α E).trans (h1 α hα E)⟩
theorem S.le (h : S b n P) {n' : ℕ} (hn : n ≤ n') : S b n' P := by
  induction hn with
  | refl => exact h
  | step _ ih => exact ih.up
theorem S.step (h : S (!b) n P) : S b (n + 1) P := let ⟨φ, h1⟩ := h; ⟨.step φ, fun α hα E => sat_step.trans (h1 α hα E)⟩
theorem S.fo {P : Rl k 0} (h : D P) : S b n fun α E => P α E Fin.elim0 :=
  let ⟨φ, h1⟩ := h; S.le (n := 0) ⟨.fo φ, fun α hα E => sat_fo.trans (h1 α hα E _ fun i => i.elim0)⟩ (Nat.zero_le n)
theorem S.all {P : Ordinal.{0} → (Fin k → Set ZFSet.{0}) → Set ZFSet.{0} → Prop} (h : S true (n + 1) fun α (E : Fin (k + 1) → Set ZFSet.{0}) => P α (Fin.tail E) (E 0)) :
    S true (n + 1) fun α E => ∀ X ⊆ V α, P α E X := by
  obtain ⟨φ, h1⟩ := h
  refine ⟨.quant φ, fun α hα E => forall₂_congr fun X _ => (h1 α hα _).trans ?_⟩
  simp only [Fin.tail_cons, Fin.cons_zero]
theorem S.exle {P : ℕ → Ordinal.{0} → (Fin k → Set ZFSet.{0}) → Prop} : ∀ l : ℕ, (∀ j ≤ l, S b n (P j)) → S b n fun α E => ∃ j ≤ l, P j α E
  | 0, h => (h 0 le_rfl).congr fun _ _ _ => by simp only [Nat.le_zero, exists_eq_left]
  | l + 1, h => ((S.exle l fun j hj => h j (hj.trans l.le_succ)).or (h (l + 1) le_rfl)).congr fun _ _ _ => by
    simp only [Nat.le_succ_iff, or_and_right, exists_or, exists_eq_left]

/-! ## Positivity in `α` is `Π¹_n` over `V_α` -/

/-- The statement of `posS`. -/
def PS (n : ℕ) : Prop := ∀ {k : ℕ} {C : Cs k 0}, DC C → S true n fun α E => Pos n α {o | C α E Fin.elim0 (os o)}
theorem DC.cl {C : Cs k 0} (h : DC C) (ρ : Fin k → Fin k') : DC fun α (E : Fin k' → Set ZFSet.{0}) e => C α (E ∘ ρ) e := D.sub h ρ id
theorem os_V {α o : Ordinal.{0}} : os o ∈ V α ↔ o < α := by simp only [V, mem_setOf_eq, rank_os]
theorem GfS {n : ℕ} (hn : ∀ j ≤ n, PS j) {R : Cs k 0} (hR : DC R) : S true n fun α E => Gf n α (R α E Fin.elim0) := by
  cases n with
  | zero =>
    refine (S.fo (P := fun α E e => ∀ i ∈ V α, Od i → ∀ a ∈ V α, Od a → ∃ y ∈ V α, Od y ∧ a ∈ y ∧ R α E e (ZFSet.pair i (ZFSet.pair (os (0 : ℕ)) y)))
      (D.all ((D.od (by vr)).imp (D.all (P := fun α E e a => Od a → ∃ y ∈ V α, Od y ∧ a ∈ y ∧ R α E (Fin.tail e) (ZFSet.pair (e 0) (ZFSet.pair (os (0 : ℕ)) y)))
        ((D.od (by vr)).imp (D.ex (P := fun α E e y => Od y ∧ e 0 ∈ y ∧ R α E (Fin.tail (Fin.tail e)) (ZFSet.pair (Fin.tail e 0) (ZFSet.pair (os (0 : ℕ)) y)))
          ((D.od (by vr)).and ((D.mem (by vr) (by vr)).and
            ((hR.wk (m' := 2) Fin.elim0).sec (u := fun e => e 1) (by vr) 0 |>.congr fun α _ E e _ => by
              rw [show Fin.tail (Fin.tail (Fin.tail e)) = Fin.tail e ∘ Fin.elim0 from funext fun i => i.elim0]; rfl))))))))).congr fun α hα E => ?_
    constructor
    · intro h i _ hi a ha' ha
      obtain ⟨i, rfl⟩ := od_iff.1 hi; obtain ⟨a, rfl⟩ := od_iff.1 ha
      obtain ⟨j, hj, h1⟩ := h i (os_V.1 ‹_›)
      obtain rfl := Nat.le_zero.1 hj
      obtain ⟨y, h2, h3, h4⟩ := pos0.1 h1 a (os_V.1 ha')
      exact ⟨os y, os_V.2 h4, od_os y, os_mem.2 h3, h2⟩
    · intro h i hi
      refine ⟨0, le_rfl, pos0.2 fun a ha => ?_⟩
      obtain ⟨y, h1, h2, h3, h4⟩ := h _ (os_V.2 hi) (od_os i) _ (os_V.2 ha) (od_os a)
      obtain ⟨y, rfl⟩ := od_iff.1 h2
      exact ⟨y, h4, os_mem.1 h3, os_V.1 h1⟩
  | succ n =>
    -- the quantifier over `i` becomes one over the class `I = {i}`
    let T : ℕ → Cs (k + 1) 0 := fun j α E e x => ∃ i ∈ V α, i ∈ E 0 ∧ R α (Fin.tail E) e (ZFSet.pair i (ZFSet.pair (os j) x))
    have hT : ∀ j, DC (T j) := fun j => D.ex (P := fun α (E : Fin (k + 1) → Set ZFSet.{0}) (e : Fin 1 → ZFSet.{0}) i => i ∈ E 0 ∧ R α (Fin.tail E) (Fin.tail e) (ZFSet.pair i (ZFSet.pair (os j) (e 0))))
      ((D.cls (by vr) 0).and (((((hR.cl Fin.succ).wk (m' := 1) Fin.elim0).sec (u := fun e => e 0) (by vr) j).sub id (Fin.cons 1 (Fin.cons 0 Fin.elim0) : Fin 2 → Fin 2)).congr fun α _ E e _ => by
        rw [show Fin.tail (Fin.tail e) = Fin.elim0 from funext fun i => i.elim0]
        show _ ↔ R α (Fin.tail E) _ (ZFSet.pair (e 0) (ZFSet.pair (os j) (e 1)))
        rw [show (Fin.tail (e ∘ (Fin.cons 1 (Fin.cons 0 Fin.elim0) : Fin 2 → Fin 2)) ∘ Fin.elim0 : Fin 0 → ZFSet.{0}) = Fin.elim0 from funext fun i => i.elim0]; rfl))
    have hs : D (k := k + 1) (m := 0) fun α E e => ∃ i ∈ V α, Od i ∧ ∀ x ∈ V α, (x ∈ E 0 ↔ x = i) :=
      D.ex ((D.od (by vr)).and (D.all (P := fun α E e x => x ∈ E 0 ↔ x = e 0) ((D.cls (by vr) 0).iff (D.eq (by vr) (by vr)))))
    refine (S.all (P := fun α E I => (¬ ∃ i ∈ V α, Od i ∧ ∀ x ∈ V α, (x ∈ I ↔ x = i)) ∨
      ∃ j ≤ n + 1, Pos j α {o | ∃ i ∈ V α, i ∈ I ∧ R α E Fin.elim0 (ZFSet.pair i (ZFSet.pair (os j) (os o)))})
      ((S.fo hs.neg).or (S.exle (n + 1) fun j hj => (hn j hj (hT j)).le hj))).congr fun α hα E => ?_
    constructor
    · intro h I _
      by_cases hI : ∃ i ∈ V α, Od i ∧ ∀ x ∈ V α, (x ∈ I ↔ x = i)
      · right
        obtain ⟨i, h1, h2, h3⟩ := hI
        obtain ⟨i, rfl⟩ := od_iff.1 h2
        obtain ⟨j, hj, h4⟩ := h i (os_V.1 h1)
        exact ⟨j, hj, h4.mono fun x hx _ => ⟨os i, h1, (h3 _ h1).2 rfl, hx⟩⟩
      · exact Or.inl hI
    · intro h i hi
      rcases h {os i} (singleton_subset_iff.2 (os_V.2 hi)) with h1 | ⟨j, hj, h1⟩
      · exact absurd ⟨os i, os_V.2 hi, od_os i, fun x _ => mem_singleton_iff⟩ h1
      · refine ⟨j, hj, h1.mono ?_⟩
        rintro x ⟨y, _, hy, h2⟩ _
        rw [mem_singleton_iff.1 hy] at h2; exact h2
theorem posS (n : ℕ) : PS n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k C hC
  cases n with
  | zero =>
    refine (S.fo (P := fun α E e => ∀ a ∈ V α, Od a → ∃ y ∈ V α, Od y ∧ a ∈ y ∧ C α E e y)
      (D.all ((D.od (by vr)).imp (D.ex (P := fun α E e y => Od y ∧ e 0 ∈ y ∧ C α E (Fin.tail e) y)
        ((D.od (by vr)).and ((D.mem (by vr) (by vr)).and (hC.app (fun i => i.succ.succ) (by vr)))))))).congr fun α hα E => ?_
    rw [pos0]
    constructor
    · intro h a ha' ha
      obtain ⟨a, rfl⟩ := od_iff.1 ha
      obtain ⟨y, h2, h3, h4⟩ := h a (os_V.1 ha')
      exact ⟨os y, os_V.2 h4, od_os y, os_mem.2 h3, h2⟩
    · intro h a ha
      obtain ⟨y, h1, h2, h3, h4⟩ := h _ (os_V.2 ha) (od_os a)
      obtain ⟨y, rfl⟩ := od_iff.1 h2
      exact ⟨y, h4, os_mem.1 h3, os_V.1 h1⟩
  | succ n =>
    have hR : ∀ {m}, DC (k := k + 1) (m := m) fun α E e x => x ∈ E 0 := D.cls (by vr) 0
    have h1 : S true (n + 1) fun α (E : Fin (k + 1) → Set ZFSet.{0}) => ¬ Gf n α (· ∈ E 0) :=
      S.step (b := true) (S.neg (GfS (fun j hj => ih j (Nat.lt_succ_of_le hj)) hR))
    have h2 : D (k := k + 1) (m := 0) fun α E e => ∃ y ∈ V α, C α (Fin.tail E) e y ∧ (∃ z ∈ y, True) ∧ Od y ∧ Gf n y.rank (· ∈ E 0) :=
      D.ex (((hC.cl Fin.succ).app Fin.succ (by vr)).and ((D.bex (u := fun e => e 0) (P := fun _ _ _ _ => True) (by vr) D.triv).and
        (GfD (u := fun e => e 0) (fun j _ => posD j) hR (by vr))))
    refine (S.all (P := fun α E R => (¬ Gf n α (· ∈ R)) ∨ ∃ y ∈ V α, C α E Fin.elim0 y ∧ (∃ z ∈ y, True) ∧ Od y ∧ Gf n y.rank (· ∈ R))
      (h1.or (S.fo h2))).congr fun α hα E => ?_
    rw [posS_iff, and_iff_right hα]
    refine forall₂_congr fun R _ => ?_
    rw [← imp_iff_not_or]
    refine imp_congr_right fun _ => ?_
    constructor
    · rintro ⟨κ, h1, h2, h3, h4⟩; exact ⟨os κ, os_V.2 h3, h1, ⟨os 0, os_mem.2 h2, trivial⟩, od_os κ, by rwa [rank_os]⟩
    · rintro ⟨y, h1, h2, ⟨z, h3, _⟩, h4, h5⟩
      obtain ⟨κ, rfl⟩ := od_iff.1 h4
      obtain ⟨a, ha, _⟩ := mem_os.1 h3
      exact ⟨κ, h2, (Ordinal.zero_le a).trans_lt ha, os_V.1 h1, by rwa [rank_os] at h5⟩
end so

/-! ## The theorem -/

/-- "There is a set, and every set is an element of a set." -/
def limF : Fm 1 0 := .and (.neg (.all (.neg (.eq 0 0)))) (.all (.neg (.all (.neg (.mem 1 0)))))
theorem sat_limF {α : Ordinal.{0}} {E : Fin 1 → Set ZFSet.{0}} : limF.Sat α E Fin.elim0 ↔ IsLimit α := by
  have h : limF.Sat α E Fin.elim0 ↔ (∃ x : ZFSet.{0}, x ∈ V α) ∧ ∀ x ∈ V α, ∃ y ∈ V α, x ∈ y := by
    simp only [limF, Fm.Sat]
    refine and_congr ?_ (forall₂_congr fun x _ => ?_)
    · push_neg; exact ⟨fun ⟨x, h, _⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, h, trivial⟩⟩
    · push_neg; rfl
  rw [h, lim_iff]
  constructor
  · rintro ⟨⟨x, hx⟩, h2⟩
    refine ⟨(Ordinal.zero_le _).trans_lt hx, fun a ha => ?_⟩
    obtain ⟨y, h3, h4⟩ := h2 _ (os_V.2 ha)
    exact ⟨y.rank, h3, by simpa only [rank_os] using ZFSet.rank_lt_of_mem h4⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨os 0, os_V.2 h1⟩, fun x hx => ?_⟩
    obtain ⟨b, h3, h4⟩ := h2 _ hx
    refine ⟨{x}, ?_, ZFSet.mem_singleton.2 rfl⟩
    show ZFSet.rank _ < α
    rw [ZFSet.rank_singleton]; exact (Order.succ_le_of_lt h4).trans_lt h3
end Ind

open Ind Own
/-- A first-order sentence is reflected by every indescribable ordinal. -/
theorem Indescribable.fo {n : ℕ} {K : Ordinal.{0}} (h : Indescribable n K) (φ : Fm 1 0) {R : Set ZFSet.{0}} (hR : R ⊆ V K)
    (h1 : φ.Sat K (fun _ => R) Fin.elim0) : ∃ α < K, φ.Sat α (fun _ => R ∩ V α) Fin.elim0 := by
  have : ∀ n, ∃ χ : SO true n 1, ∀ α E, χ.Sat α E ↔ φ.Sat α E Fin.elim0 := fun n => by
    induction n with
    | zero => exact ⟨.fo φ, fun _ _ => Iff.rfl⟩
    | succ n ih => obtain ⟨χ, h1⟩ := ih; obtain ⟨χ', h2⟩ := up_ex χ; exact ⟨χ', fun α E => (h2 α E).trans (h1 α E)⟩
  obtain ⟨χ, h2⟩ := this n
  obtain ⟨α, h3, h4⟩ := h χ R hR ((h2 _ _).2 h1)
  exact ⟨α, h3, (h2 _ _).1 h4⟩
theorem Indescribable.limit {n : ℕ} {K : Ordinal.{0}} (h : Indescribable n K) : IsLimit K := by
  -- `K ≠ 0`: a true sentence is reflected
  obtain ⟨α, h1, _⟩ := h.fo (.all (.eq 0 0)) (empty_subset _) fun _ _ => rfl
  refine isLimit_iff.2 ⟨((Ordinal.zero_le α).trans_lt h1).ne', Order.isSuccPrelimit_of_succ_lt fun a ha => ?_⟩
  -- "`R` is not empty" for `R = {a}`
  obtain ⟨β, h2, h3⟩ := h.fo (.neg (.all (.neg (.cls 0 0)))) (R := {os a}) (singleton_subset_iff.2 (os_V.2 ha))
    fun g => g (os a) (os_V.2 ha) rfl
  simp only [Fm.Sat] at h3
  push_neg at h3
  obtain ⟨x, h4, h5, _⟩ := h3
  have h6 : x = os a := h5
  subst h6
  exact (Order.succ_le_of_lt (os_V.1 h4)).trans_lt h2
/-- **`Π¹_n`-indescribable ordinals are `(n+1)`-positive.** -/
theorem Indescribable.pos {n : ℕ} {K : Ordinal.{0}} (h : Indescribable n K) : Pos (n + 1) K univ := by
  have hl := h.limit
  refine posS_iff.2 ⟨hl, fun R hR hG => ?_⟩
  obtain ⟨φ, h1⟩ := GfS (n := n) (k := 1) (R := fun α E e x => x ∈ E 0) (fun j _ => posS j) (D.cls (u := fun e => e 0) (by vr) 0)
  have h3 : ∃ χ : SO true n 1, ∀ α E, χ.Sat α E ↔ limF.Sat α E Fin.elim0 := by
    clear * -
    induction n with
    | zero => exact ⟨.fo limF, fun _ _ => Iff.rfl⟩
    | succ n ih => obtain ⟨χ, h1⟩ := ih; obtain ⟨χ', h2⟩ := up_ex χ; exact ⟨χ', fun α E => (h2 α E).trans (h1 α E)⟩
  obtain ⟨χ, h3⟩ := h3
  obtain ⟨θ, h4⟩ := merge χ φ id id
  obtain ⟨κ, h5, h6⟩ := h θ R hR ((h4 _ _).2 ⟨(h3 _ _).2 (sat_limF.2 hl), (h1 K hl _).2 hG⟩)
  obtain ⟨h7, h8⟩ := (h4 _ _).1 h6
  have h9 : IsLimit κ := sat_limF.1 ((h3 _ _).1 h7)
  exact ⟨κ, trivial, h9.pos, h5, ((h1 κ h9 _).1 h8).congr fun _ _ _ _ _ g => g.1⟩
end ROCF

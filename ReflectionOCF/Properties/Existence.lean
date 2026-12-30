import Mathlib.Data.W.Cardinal
import Mathlib.SetTheory.Cardinal.Ordinal
import ReflectionOCF.Definition.Psi

/-!
# Main properties of the collapsing functions

* `Mh.refl`: "`π ∈ Mh_k(ξ)`" is reflected by every set that is positive at a level `≥ k`.
* `Mh.sn`: if `π ∈ Mh_k(ξ) ∩ Mh_{k+1}(η)` is `k`-positive, then `π ∈ Mh_k(ξ + Λ^η·c)` for **every** `c`. This is the step that turns reflection of one level into
  a hierarchy at the level below; the proof is an induction on `c`.
* `psi_lt`: `ψ_π^ν(a) < π` whenever the parameters are in the hull of `π` and `π` reflects on `ν`.
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Own
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ## Sizes -/
def dgw {C : Type} : WType (fun a : Option C => Fin (match a with | none => 0 | some _ => 2)) → Dg C :=
  WType.elim _ fun a => match a with
    | ⟨none, _⟩ => .nil
    | ⟨some c, f⟩ => .sn (f 0) (f 1) c
theorem dgw_surj {C : Type} : Function.Surjective (dgw (C := C)) := by
  intro x
  induction x with
  | nil => exact ⟨.mk none Fin.elim0, rfl⟩
  | sn x y c h1 h2 =>
    obtain ⟨t, rfl⟩ := h1; obtain ⟨u, rfl⟩ := h2
    exact ⟨.mk (some c) ![t, u], rfl⟩
theorem mk_Dg (C : Type) : #(Dg C) ≤ max #C ℵ₀ := by
  refine (mk_le_of_surjective dgw_surj).trans (WType.cardinalMk_le_max_aleph0_of_finite'.trans (max_le ?_ (le_max_right _ _)))
  rw [Cardinal.lift_id, mk_option]
  exact (add_le_max _ _).trans (max_le (max_le (le_max_left _ _) (one_le_aleph0.trans (le_max_right _ _))) (le_max_right _ _))
theorem mk_seq (N : ℕ) (C : Type) : #(Fin N → Dg C) ≤ max #C ℵ₀ := by
  rw [mk_pi, prod_const, Cardinal.lift_id, Cardinal.lift_id, mk_fin]
  exact (power_le_power_right (mk_Dg C)).trans (by exact_mod_cast power_nat_le (n := N) (le_max_right #C ℵ₀))
instance : Countable (Dg ℕ) := mk_le_aleph0_iff.1 ((mk_Dg ℕ).trans (by simp))
instance (N : ℕ) : Countable (Fin N → Dg ℕ) := mk_le_aleph0_iff.1 ((mk_seq N ℕ).trans (by simp))

variable {N : ℕ} {K : Ordinal.{0}}
section Size
variable (N)
/-- Shapes of hull terms: base points; the operations; collapses with a skeleton of `ν` and the number of its coefficients. -/
abbrev Sh (γ : Type) : Type := γ ⊕ (Fin 6 ⊕ (ℕ × (Fin N → Dg ℕ)))
def shar {γ : Type} : Sh N γ → ℕ
  | .inl _ => 0
  | .inr (.inl i) => ![0, 0, 2, 1, 2, 1] i
  | .inr (.inr p) => p.1 + 2
abbrev Tm (γ : Type) : Type := WType fun a : Sh N γ => Fin (shar N a)
theorem mk_Tm (γ : Type) : #(Tm N γ) ≤ max #γ ℵ₀ := by
  refine WType.cardinalMk_le_max_aleph0_of_finite'.trans (max_le ?_ (le_max_right _ _))
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact (Cardinal.add_le_max _ _).trans (max_le (max_le (le_max_left _ _) (Cardinal.mk_le_aleph0.trans (le_max_right _ _))) (le_max_right _ _))
def skel (n : ℕ) (σ : Fin N → Dg ℕ) (p : ℕ → Ordinal.{0}) (i : ℕ) : Deg := if h : i < N then (σ ⟨i, h⟩).map p else .nil
def tv (K : Ordinal.{0}) {γ : Ordinal.{0}} : (a : Sh N γ.toType) → (Fin (shar N a) → Ordinal.{0}) → Ordinal.{0}
  | .inl x, _ => tp x
  | .inr (.inl 0), _ => 0
  | .inr (.inl 1), _ => K
  | .inr (.inl 2), p => p (0 : Fin 2) ♯ p (1 : Fin 2)
  | .inr (.inl 3), p => ω ^ p (0 : Fin 1)
  | .inr (.inl 4), p => veblen (p (0 : Fin 2)) (p (1 : Fin 2))
  | .inr (.inl 5), p => nxt (p (0 : Fin 1))
  | .inr (.inr ⟨n, σ⟩), p => psi N K (p (0 : Fin (n + 2))) (skel N n σ fun j => if h : j < n then p (⟨j + 2, by omega⟩ : Fin (n + 2)) else 0) (p (1 : Fin (n + 2)))
def tev (K : Ordinal.{0}) {γ : Ordinal.{0}} : Tm N γ.toType → Ordinal.{0} := WType.elim _ fun a => tv N K a.1 a.2
variable {N}
theorem map_map {C D E : Type*} (f : C → D) (g : D → E) : ∀ x : Dg C, (x.map f).map g = x.map (g ∘ f)
  | .nil => rfl
  | .sn x y c => by simp only [Dg.map, map_map f g x, map_map f g y, Function.comp]
theorem map_id' {C : Type*} {f : C → C} : ∀ {x : Dg C}, (∀ c ∈ x.cf, f c = c) → x.map f = x
  | .nil, _ => rfl
  | .sn x y c, h => by
    simp only [Dg.map, map_id' fun c hc => h c (Or.inl (Or.inl hc)), map_id' fun c hc => h c (Or.inl (Or.inr hc)), h c (Or.inr rfl)]
theorem tev_surj {s : Stg} {γ x : Ordinal.{0}} (h : x ∈ H N K s (Iio γ)) : ∃ t : Tm N γ.toType, tev N K t = x := by
  refine H_ind (P := fun x => ∃ t : Tm N γ.toType, tev N K t = x) h ?_ ⟨.mk (.inr (.inl 0)) Fin.elim0, rfl⟩ ⟨.mk (.inr (.inl 1)) Fin.elim0, rfl⟩ ?_ ?_ ?_ ?_
  · intro x h; obtain ⟨y, rfl⟩ := tp_surj h; exact ⟨.mk (.inl y) Fin.elim0, rfl⟩
  · rintro _ _ ⟨t, rfl⟩ ⟨u, rfl⟩; exact ⟨.mk (.inr (.inl 2)) ![t, u], rfl⟩
  · rintro _ ⟨t, rfl⟩ _; exact ⟨.mk (.inr (.inl 3)) ![t], rfl⟩
  · rintro _ ⟨t, rfl⟩ _; exact ⟨.mk (.inr (.inl 5)) ![t], rfl⟩
  · rintro π b ν _ _ _ ⟨t, rfl⟩ ⟨u, rfl⟩ _ h4 _ _
    classical
    -- enumerate the coefficients
    set S := (cfs_fin (N := N) ν).toFinset with hS
    have hS' : ∀ c, c ∈ S ↔ c ∈ cfs N ν := fun c => by simp [hS]
    let e := S.equivFin
    have h5 : ∀ j : Fin S.card, ∃ v : Tm N γ.toType, tev N K v = (e.symm j).1 := fun j => h4 _ ((hS' _).1 (e.symm j).2)
    choose v hv using h5
    let idx : Ordinal.{0} → ℕ := fun c => if h : c ∈ S then (e ⟨c, h⟩ : ℕ) else 0
    let σ : Fin N → Dg ℕ := fun i => (ν i).map idx
    refine ⟨.mk (.inr (.inr ⟨S.card, σ⟩)) (Fin.cons t (Fin.cons u v)), ?_⟩
    show psi N K (tev N K t) (skel N S.card σ fun j => if h : j < S.card then tev N K ((Fin.cons t (Fin.cons u v) : Fin (S.card + 2) → Tm N γ.toType) ⟨j + 2, by omega⟩) else 0)
      (tev N K u) = _
    refine psi_ext fun i h1 h2 => ?_
    simp only [skel, dif_pos h2, σ]
    rw [map_map]
    refine map_id' fun c hc => ?_
    have hcS : c ∈ S := (hS' c).2 ⟨i, h1, h2, hc⟩
    simp only [Function.comp, idx, dif_pos hcS, dif_pos (e ⟨c, hcS⟩).2]
    show tev N K (v ⟨(e ⟨c, hcS⟩ : ℕ), _⟩) = c
    rw [hv]; simp
end Size

/-! ## Families indexed by sets of size `π` -/
theorem Rg.add {π x y : Ordinal.{0}} (h : Rg π) (hx : x < π) (hy : y < π) : x + y < π := by
  obtain ⟨c, h1, h2, rfl⟩ := h; exact principal_add_ord h2.le hx hy
theorem Rg.mul {π x y : Ordinal.{0}} (h : Rg π) (hx : x < π) (hy : y < π) : x * y < π := by
  obtain ⟨c, h1, h2, rfl⟩ := h; exact principal_mul_ord h2.le hx hy
/-- Diagonal intersections over an increasing continuous family `A` of index sets, `A γ` of size `< π` for `γ < π`. -/
theorem Pos.fam {n : ℕ} {π : Ordinal.{0}} {X : Set Ordinal.{0}} (h : Pos (n + 1) π X) (hπ : Rg π) {J : Type 1} [Inhabited J] (A : Ordinal.{0} → Set J)
    (hA : ∀ γ < π, ∃ (ι : Type) (f : ι → J), #ι < π.card ∧ A γ ⊆ range f) (hc : ∀ κ, IsLimit κ → ∀ j ∈ A κ, ∃ y < κ, j ∈ A y) (hm : ∀ y z, y ≤ z → A y ⊆ A z)
    (l : J → ℕ) (Y : J → Set Ordinal.{0}) (hY : ∀ j ∈ A π, l j ≤ n ∧ Pos (l j) π (Y j)) :
    Pos (n + 1) π {κ | κ ∈ X ∧ IsLimit κ ∧ ∀ j ∈ A κ, l j ≤ n ∧ Pos (l j) κ (Y j)} := by
  classical
  have h0 := hπ.limit.pos
  -- enumerate `A γ` by ordinals below some `d < π`
  have h1 : ∀ γ < π, ∃ (d : Ordinal.{0}) (g : Ordinal.{0} → J), d < π ∧ ∀ j ∈ A γ, ∃ i < d, g i = j := by
    intro γ hγ
    obtain ⟨ι, f, h2, h3⟩ := hA γ hγ
    let r := WellOrderingRel (α := ι)
    refine ⟨Ordinal.type r, fun i => if hi : i < Ordinal.type r then f (Ordinal.enum r ⟨i, hi⟩) else default, ?_, fun j hj => ?_⟩
    · obtain ⟨c, h4, h5, rfl⟩ := id hπ
      rw [Cardinal.lt_ord, card_type]; rwa [Cardinal.card_ord] at h2
    · obtain ⟨x, rfl⟩ := h3 hj
      have h4 := Ordinal.typein_lt_type r x
      exact ⟨Ordinal.typein r x, h4, by
        dsimp only; rw [dif_pos (show Ordinal.typein r x < _ from h4)]; exact congrArg f (Ordinal.enum_typein r x)⟩
  choose! d g hd hg using h1
  let un : Ordinal.{0} → Ordinal.{0} × Ordinal.{0} := fun p => if h : ∃ q : Ordinal.{0} × Ordinal.{0}, pr q.1 q.2 = p then h.choose else (0, 0)
  have hun : ∀ a b, un (pr a b) = (a, b) := by
    intro a b
    have h : ∃ q : Ordinal.{0} × Ordinal.{0}, pr q.1 q.2 = pr a b := ⟨(a, b), rfl⟩
    simp only [un, dif_pos h]
    obtain ⟨h2, h3⟩ := pr_inj h.choose_spec
    exact Prod.ext h2 h3
  let e : Ordinal.{0} → J := fun p => g (un p).1 (un p).2
  have hpr : ∀ a b, a < π → b < π → pr a b < π := fun a b ha hb => Rg.add hπ (Rg.mul hπ (Rg.add hπ ha hb) (Rg.add hπ ha hb)) ha
  have hb : ∀ γ < π, ∃ b < π, ∀ i < d γ, pr γ i < b := by
    intro γ hγ
    obtain ⟨b, h2, h3⟩ := hπ.sup (ι := (d γ).toType) (by rw [mk_toType]; exact (le_max_left _ _).trans_lt (hπ.card_lt (hd γ hγ))) (fun x => pr γ (tp x))
      fun x => hpr _ _ hγ ((tp_lt x).trans (hd γ hγ))
    refine ⟨b, h2, fun i hi => ?_⟩
    obtain ⟨x, rfl⟩ := tp_surj hi; exact h3 x
  choose! b hbπ hb using hb
  have h2 := (h.inter (l := fun p => if e p ∈ A π then l (e p) else 0) (Y := fun p => if e p ∈ A π then Y (e p) else Set.univ) (fun i hi => by
    dsimp only
    split_ifs with h3
    · exact hY _ h3
    · exact ⟨Nat.zero_le _, (h.le (Nat.zero_le _)).univ⟩)).cl (f := b) hbπ
  refine h2.mono ?_
  rintro κ ⟨⟨h3, h4, h5⟩, h6, h7⟩ hκ
  refine ⟨h3, h6, fun j hj => ?_⟩
  obtain ⟨y, hy, h8⟩ := hc κ h6 j hj
  obtain ⟨i, hi, rfl⟩ := hg y (hy.trans hκ) j h8
  have h9 := h5 (pr y i) ((hb y (hy.trans hκ) i hi).trans (h7 y hy))
  have e1 : e (pr y i) = g y i := by simp only [e, hun]
  simp only [e1, if_pos (hm _ _ hκ.le hj)] at h9
  exact h9

/-! ## Reflection of degrees -/
theorem Pos.rg {n : ℕ} {π : Ordinal.{0}} {X : Set Ordinal.{0}} (h : Pos (n + 1) π X) : Rg π := by
  refine Stat.regular (A := Set.univ) (fun g hg => ?_) (posS.1 h).1
  obtain ⟨κ, h1, h2, h3⟩ := (h.cl hg).ex (posS.1 h).1.pos
  exact ⟨κ, trivial, h2, h3, h1.2.2⟩
/-- `Mh_i(ν_i)` for `k ≤ i < N`. -/
def Mhs (N : ℕ) (K : Ordinal.{0}) (k : ℕ) (ν : ℕ → Deg) : Set Ordinal.{0} := {κ | ∀ i, k ≤ i → i < N → Mh N (Hc N K) κ i (ν i)}
theorem Mh.iff {π : Ordinal.{0}} {k : ℕ} {ξ : Deg} : Mh N (Hc N K) π k ξ ↔ (ξ ≠ .nil → Pos (k - 1) π univ) ∧
    ∀ ν : ℕ → Deg, Dg.Lt N ν k ξ → (∀ i, k ≤ i → i < N → Coh (Hc N K) (Iio π) (ν i)) → Pos (k - 1) π (Mhs N K k ν) := by
  rw [Mh]
  refine and_congr Iff.rfl (forall_congr' fun ν => forall₂_congr fun _ _ => ⟨fun h => h.mono fun κ hκ _ => hκ.2, fun h => h.mono fun κ hκ h1 => ⟨h1, hκ⟩⟩)
theorem Mh.nil {π : Ordinal.{0}} {k : ℕ} : Mh N (Hc N K) π k .nil := Mh.iff.2 ⟨fun h => absurd rfl h, fun ν h => absurd h.ne id⟩
theorem Mh.anti {π : Ordinal.{0}} {k : ℕ} {ξ ζ : Deg} (h : Mh N (Hc N K) π k ζ) (hz : ζ ≠ .nil) (hξ : ξ ≤ ζ) : Mh N (Hc N K) π k ξ :=
  Mh.iff.2 ⟨fun _ => (Mh.iff.1 h).1 hz, fun ν h1 => (Mh.iff.1 h).2 ν (h1.mono hξ)⟩
theorem Coh.mono {X Y : Set Ordinal.{0}} {ξ : Deg} (h : Coh (Hc N K) X ξ) (hX : X ⊆ Y) : Coh (Hc N K) Y ξ := fun c hc => H_mono le_rfl hX (h c hc)

/-- **`π ∈ Mh_k(ξ)` is reflected** by every set that is positive in `π` at a level `≥ k`. -/
theorem Mh.refl {π : Ordinal.{0}} {k n : ℕ} {ξ : Deg} {X : Set Ordinal.{0}} (h : Mh N (Hc N K) π k ξ) (hk : k < N) (hkn : k - 1 ≤ n) (hX : Pos (n + 1) π X) :
    Pos (n + 1) π {κ | κ ∈ X ∧ Mh N (Hc N K) κ k ξ} := by
  classical
  have hπ := hX.rg
  by_cases hξ : ξ = .nil
  · subst hξ; exact hX.mono fun κ hκ _ => ⟨hκ, Mh.nil⟩
  obtain ⟨h1, h2⟩ := Mh.iff.1 h
  let nr : (ℕ → Deg) → ℕ → Deg := fun ν i => if k ≤ i ∧ i < N then ν i else .nil
  have enr : ∀ ν i, k ≤ i → i < N → nr ν i = ν i := fun ν i h1 h2 => if_pos ⟨h1, h2⟩
  have eM : ∀ ν, Mhs N K k (nr ν) = Mhs N K k ν := fun ν => by
    ext κ; exact forall_congr' fun i => forall₂_congr fun h1 h2 => by rw [enr ν i h1 h2]
  let A : Ordinal.{0} → Set (ℕ → Deg) := fun γ => {ν | Dg.Lt N ν k ξ ∧ (∀ i, k ≤ i → i < N → Coh (Hc N K) (Iio γ) (ν i)) ∧ nr ν = ν}
  haveI : Inhabited (ℕ → Deg) := ⟨fun _ => .nil⟩
  have h3 := (hX.inter1 hkn (h1 hξ)).fam hπ A (fun γ hγ => ?_) (fun κ hκ ν hν => ?_) (fun y z hyz ν hν => ⟨hν.1, fun i h1 h2 => (hν.2.1 i h1 h2).mono (Iio_subset_Iio hyz), hν.2.2⟩)
    (fun _ => k - 1) (fun ν => Mhs N K k ν) fun ν hν => ⟨hkn, h2 ν hν.1 hν.2.1⟩
  · refine h3.mono ?_
    rintro κ ⟨⟨h4, h5⟩, h6, h7⟩ _
    refine ⟨h4, Mh.iff.2 ⟨fun _ => h5, fun ν hν hc => ?_⟩⟩
    have := (h7 (nr ν) ⟨hν.congr (fun i h1 h2 => (enr ν i h1 h2).symm) hk, fun i h1 h2 => by rw [enr ν i h1 h2]; exact hc i h1 h2, by
      funext i; simp only [nr]; split_ifs <;> rfl⟩).2
    exact (eM ν) ▸ this
  · -- size
    refine ⟨Fin N → Dg (Tm N γ.toType), fun t i => if h : k ≤ i ∧ i < N then (t ⟨i, h.2⟩).map (tev N K) else .nil, ?_, ?_⟩
    · refine (mk_seq N _).trans_lt (max_lt ((mk_Tm N _).trans_lt ?_) ((le_max_right _ _).trans_lt (hπ.card_lt hγ)))
      rw [mk_toType]; exact hπ.card_lt hγ
    · rintro ν ⟨_, h4, h5⟩
      have h6 : ∀ x : Deg, Coh (Hc N K) (Iio γ) x → ∃ t : Dg (Tm N γ.toType), t.map (tev N K) = x := by
        intro x
        induction x with
        | nil => exact fun _ => ⟨.nil, rfl⟩
        | sn x y c h1 h2 =>
          intro h
          obtain ⟨t, rfl⟩ := h1 fun d hd => h d (Or.inl (Or.inl hd))
          obtain ⟨u, rfl⟩ := h2 fun d hd => h d (Or.inl (Or.inr hd))
          obtain ⟨v, rfl⟩ := tev_surj (h c (Or.inr rfl))
          exact ⟨.sn t u v, rfl⟩
      have h7 : ∀ i : Fin N, ∃ t : Dg (Tm N γ.toType), k ≤ i.1 → t.map (tev N K) = ν i.1 := fun i => by
        by_cases hi : k ≤ i.1
        · obtain ⟨t, ht⟩ := h6 _ (h4 i.1 hi i.2); exact ⟨t, fun _ => ht⟩
        · exact ⟨.nil, fun h => absurd h hi⟩
      choose t ht using h7
      refine ⟨t, ?_⟩
      rw [← h5]; funext i; simp only [nr]
      split_ifs with hi
      · exact ht ⟨i, hi.2⟩ hi.1
      · rfl
  · -- continuity
    have m : ∀ (p : Ordinal.{0} × ℕ) (y z : Ordinal.{0}), y ≤ z → True := fun _ _ _ _ => trivial
    have h4 : ∀ c ∈ {c | ∃ i, k ≤ i ∧ i < N ∧ c ∈ (ν i).cf}, ∃ y < κ, c ∈ Hc N K c (Iio y) := by
      rintro c ⟨i, h4, h5, h6⟩; exact H_cont hκ (hν.2.1 i h4 h5 c h6)
    obtain ⟨y, hy, h5⟩ := fin_bd hκ.pos (S := {c | ∃ i, k ≤ i ∧ i < N ∧ c ∈ (ν i).cf}) (by
      refine ((finite_lt_nat N).biUnion fun i _ => (ν i).cf_fin).subset ?_
      rintro c ⟨i, _, h, h'⟩; exact mem_biUnion h h') (P := fun c y => c ∈ Hc N K c (Iio y)) (fun c y z hyz h => H_mono le_rfl (Iio_subset_Iio hyz) h) h4
    exact ⟨y, hy, hν.1, fun i h6 h7 c hc => h5 c ⟨i, h6, h7, hc⟩, hν.2.2⟩

/-- **The step between levels.** -/
theorem Mh.sn {π : Ordinal.{0}} {k : ℕ} {ξ η : Deg} (hk : 1 ≤ k) (hkN : k < N) (hπ : Pos k π univ) (h : Mh N (Hc N K) π k ξ)
    (h' : k + 1 < N → Mh N (Hc N K) π (k + 1) η) (hη : N ≤ k + 1 → η = .nil) (c : Ordinal.{0}) : Mh N (Hc N K) π k (.sn ξ η c) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  induction c using WellFoundedLT.induction with
  | ind c ih =>
  refine Mh.iff.2 ⟨fun _ => hπ.pred, fun ν hν hc => ?_⟩
  -- it suffices to have a `k`-positive set of `κ ∈ Mh_i(ν_i)`, `i > k`
  have key : ∀ {p y : Deg} {d : Ordinal.{0}}, p = ξ ∧ y = η ∧ d < c → ν (n + 1) = .sn p y d → Pos (n + 1) π (Mhs N K (n + 1 + 1) ν) → Pos n π (Mhs N K (n + 1) ν) := by
    rintro _ _ d ⟨rfl, rfl, hd⟩ h1 h2
    have h3 := (ih d hd).refl hkN le_rfl h2
    refine h3.pred.mono ?_
    rintro κ ⟨h4, h5⟩ _ i hi hi'
    rcases hi.eq_or_lt with rfl | hi
    · rw [h1]; exact h5
    · exact h4 i hi hi'
  have low : ∀ {p y : Deg} {d : Ordinal.{0}}, ξ.Rd p y d → ν (n + 1) = .sn p y d → (Dg.Lt N ν (n + 1 + 1) y ∨ ∀ i, n + 1 < i → i < N → ν i = .nil) → Pos n π (Mhs N K (n + 1) ν) :=
    fun h1 h2 h3 => (Mh.iff.1 h).2 ν (h3.elim (.mk h1 h2) (.fin h1 h2)) hc
  cases hν with
  | @mk _ _ p y d h1 h2 h3 =>
    rcases h1 with h1 | h1
    · exact low h1 h2 (Or.inl h3)
    · refine key h1 h2 ?_
      obtain ⟨_, rfl, _⟩ := h1
      rcases Nat.lt_or_ge (n + 1 + 1) N with h4 | h4
      · exact (Mh.iff.1 (h' h4)).2 ν h3 fun i hi hi' => hc i (by omega) hi'
      · rw [hη h4] at h3; exact absurd h3.ne id
  | @fin _ _ p y d h1 h2 h3 =>
    rcases h1 with h1 | h1
    · exact low h1 h2 (Or.inr h3)
    · exact key h1 h2 (hπ.mono fun κ _ _ i hi hi' => by rw [h3 i (by omega) hi']; exact Mh.nil)

/-! ## Existence of collapses -/
/-- Closure points of the hulls. -/
theorem hull_club (s : Stg) {π : Ordinal.{0}} (hπ : Rg π) : ∃ f : Ordinal.{0} → Ordinal.{0}, (∀ x < π, f x < π) ∧ ∀ κ < π, IsLimit κ → (∀ x < κ, f x < κ) →
    ∀ x ∈ H N K s (Iio κ), x < π → x < κ := by
  classical
  have hb : ∀ γ < π, ∃ b < π, ∀ x ∈ H N K s (Iio γ), x < π → x < b := by
    intro γ hγ
    obtain ⟨b, hb, h⟩ := hπ.sup ((mk_Tm N γ.toType).trans_lt (by rw [mk_toType]; exact hπ.card_lt hγ))
      (fun t => if tev N K t < π then tev N K t else 0) (fun t => by dsimp only; split_ifs with h; exacts [h, hπ.limit.pos])
    refine ⟨b, hb, fun x hx hxπ => ?_⟩
    obtain ⟨t, rfl⟩ := tev_surj hx
    have := h t; rwa [if_pos hxπ] at this
  choose! b hbπ hb using hb
  refine ⟨b, hbπ, fun κ hκ hl hc x hx hxπ => ?_⟩
  obtain ⟨γ, hγ, h1⟩ := H_cont hl hx
  exact (hb γ (hγ.trans hκ) x h1 hxπ).trans (hc γ hγ)
/-- **`ψ_π^ν(a) < π`**, if the parameters lie in the hull of `π` and `π` reflects on `ν`. -/
theorem psi_lt {π a : Ordinal.{0}} {ν : ℕ → Deg} (hπ : Pos 1 π (Mhs N K 2 ν)) (h1 : π ∈ Hc N K a (Iio π)) (h2 : a ∈ Hc N K a (Iio π))
    (h3 : ∀ c ∈ cfs N ν, c ∈ Hc N K a (Iio π) ∧ c ∈ Hc N K c (Iio π)) : psi N K π ν a < π := by
  have hr := hπ.rg
  have hl := hr.limit
  obtain ⟨f, hf, hf'⟩ := hull_club (N := N) (K := K) (st a (code N K ν)) hr
  obtain ⟨y1, hy1, g1⟩ := H_cont hl h1
  obtain ⟨y2, hy2, g2⟩ := H_cont hl h2
  obtain ⟨y3, hy3, g3⟩ := fin_bd hl.pos (cfs_fin (N := N) ν) (P := fun c y => c ∈ Hc N K a (Iio y) ∧ c ∈ Hc N K c (Iio y))
    (fun c y z hyz h => ⟨H_mono le_rfl (Iio_subset_Iio hyz) h.1, H_mono le_rfl (Iio_subset_Iio hyz) h.2⟩) (fun c hc => by
      obtain ⟨y, hy, g⟩ := H_cont hl (h3 c hc).1
      obtain ⟨z, hz, g'⟩ := H_cont hl (h3 c hc).2
      exact ⟨max y z, max_lt hy hz, H_mono le_rfl (Iio_subset_Iio (le_max_left _ _)) g, H_mono le_rfl (Iio_subset_Iio (le_max_right _ _)) g'⟩)
  obtain ⟨κ, ⟨h4, h5, h6⟩, h7, h8⟩ := (hπ.cl hf).ex (max_lt hy1 (max_lt hy2 hy3))
  have k1 := (le_max_left _ _).trans h7.le
  have k2 := ((le_max_left _ _).trans (le_max_right _ _)).trans h7.le
  have k3 := ((le_max_right _ _).trans (le_max_right _ _)).trans h7.le
  refine (psi_le_cand ⟨h8, h4, fun i hi hi' c hc => H_mono le_rfl (Iio_subset_Iio k3) (g3 c ⟨i, hi, hi', hc⟩).2,
    fun i hi hi' c hc => H_mono le_rfl (Iio_subset_Iio k3) (g3 c ⟨i, hi, hi', hc⟩).1, hf' κ h8 h5 h6, H_mono le_rfl (Iio_subset_Iio k1) g1, H_mono le_rfl (Iio_subset_Iio k2) g2⟩).trans_lt h8
end ROCF.Own

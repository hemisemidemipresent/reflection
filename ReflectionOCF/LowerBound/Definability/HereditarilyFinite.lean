import ReflectionOCF.LowerBound.Definability.Uniform

/-!
# Relations given by finitely many Horn clauses are definable over the hereditarily finite sets

`BT`: binary trees, coded in `Hf` by `cB`. A program is a list of clauses `head ← body` with patterns over variables `0, …, K-1`. `Der P t`: `t` is derivable.
`un_rel`: for every program and pattern `J` in two (or one, three) variables there is one formula that defines `{(a, b) : Der P (J a b)}`.
-/
namespace ROCF.Lb
open Fml Set
set_option linter.unusedVariables false

inductive BT
  | lf
  | nd (a b : BT)
inductive Pat (K : ℕ)
  | v (i : Fin K)
  | lf
  | nd (a b : Pat K)
def Pat.sub {K : ℕ} (σ : Fin K → BT) : Pat K → BT
  | v i => σ i
  | lf => .lf
  | nd a b => .nd (a.sub σ) (b.sub σ)
structure Cla (K : ℕ) where
  hd : Pat K
  bd : List (Pat K)
inductive Der {K : ℕ} (P : List (Cla K)) : BT → Prop
  | mk (c : Cla K) (hc : c ∈ P) (σ : Fin K → BT) (h : ∀ b ∈ c.bd, Der P (b.sub σ)) : Der P (c.hd.sub σ)

section
variable {N : Type} (E : N → N → Prop)
/-- `y` codes a tree. -/
def IsC (y : N) : Prop := ∃ U, E y U ∧ ∀ S, (∀ z, E z S → E z U) → (∀ z, E z U → ((∀ x, ¬ E x z) ∨ ∃ a b, E a S ∧ E b S ∧ Pr E z a b) → E z S) → E y S
/-- `y` is the value of a pattern. -/
def PS {K : ℕ} : Pat K → N → (Fin K → N) → Prop
  | .v i, y, e => y = e i
  | .lf, y, _ => ∀ x, ¬ E x y
  | .nd p q, y, e => ∃ a b, PS p a e ∧ PS q b e ∧ Pr E y a b
def Fw1 {K : ℕ} (S U : N) (c : Cla K) (e : Fin K → N) : Prop := (∀ i, IsC E (e i)) → (∀ b ∈ c.bd, ∃ y, PS E b y e ∧ E y S) → ∀ y, PS E c.hd y e → E y U → E y S
/-- `S` is closed under the clauses inside `U`. -/
def Fw {K : ℕ} (P : List (Cla K)) (S U : N) : Prop := ∀ c ∈ P, ∀ e, Fw1 E S U c e
def Dv {K : ℕ} (P : List (Cla K)) (x : N) : Prop := ∃ U, E x U ∧ ∀ S, (∀ z, E z S → E z U) → Fw E P S U → E x S
end

theorem un_isC : Un 1 fun N E v => IsC E (v 0) := by unfold IsC; un [un_pr]
theorem un_ps {K : ℕ} : ∀ p : Pat K, Un (K + 1) fun N E v => PS E p (v 0) (Fin.tail v)
  | .v i => (Un.eq 0 i.succ).cg fun N E v => Iff.rfl
  | .lf => by
    refine Un.cg (R := fun N E v => ∀ x, ¬ E x (v 0)) (fun N E v => Iff.rfl) ?_
    un []
  | .nd p q => by
    refine Un.cg (R := fun N E v => ∃ a b, PS E p a (Fin.tail v) ∧ PS E q b (Fin.tail v) ∧ Pr E (v 0) a b) (fun N E v => Iff.rfl) ?_
    refine Un.ex (Un.ex (Un.and ?_ (Un.and ?_ (un_pr.sb ![2, 1, 0]))))
    · refine ((un_ps p).sb (Fin.cons 1 fun i => i.succ.succ.succ)).cg fun N E v => iff_of_eq (congrArg₂ (PS E p) rfl rfl)
    · refine ((un_ps q).sb (Fin.cons 0 fun i => i.succ.succ.succ)).cg fun N E v => iff_of_eq (congrArg₂ (PS E q) rfl rfl)
theorem un_lst {k : ℕ} {α : Type} {R : α → ∀ N : Type, (N → N → Prop) → (Fin k → N) → Prop} : ∀ l : List α, (∀ a ∈ l, Un k (R a)) → Un k fun N E v => ∀ a ∈ l, R a N E v
  | [], _ => Un.tr.cg fun N E v => by simp
  | a :: l, h => ((h a (List.mem_cons_self)).and (un_lst l fun b hb => h b (List.mem_cons_of_mem _ hb))).cg fun N E v => by simp
theorem un_dv {K : ℕ} (P : List (Cla K)) : Un 1 fun N E v => Dv E P (v 0) := by
  have h1 : ∀ c : Cla K, Un 2 fun N E v => ∀ e, Fw1 E (v 0) (v 1) c e := by
    intro c
    refine Un.allv ?_
    have hc : Un (K + 2) fun N E w => ∀ i : Fin K, IsC E (w (Fin.castAdd 2 i)) :=
      (un_lst (R := fun (i : Fin K) N E w => IsC E (w (Fin.castAdd 2 i))) (List.finRange K) fun i _ => Un.s1 un_isC _).cg fun N E w => by simp
    have hb : Un (K + 2) fun N E w => ∀ b ∈ c.bd, ∃ y, PS E b y (fun i => w (Fin.castAdd 2 i)) ∧ E y (w (Fin.natAdd K 0)) := by
      refine un_lst (R := fun b N E w => ∃ y, PS E b y (fun i => w (Fin.castAdd 2 i)) ∧ E y (w (Fin.natAdd K 0))) c.bd fun b _ => ?_
      refine Un.ex (Un.and ?_ ((Un.mem 0 (Fin.natAdd K (0 : Fin 2)).succ).cg fun N E v => Iff.rfl))
      exact ((un_ps b).sb (Fin.cons 0 fun i => (Fin.castAdd 2 i).succ)).cg fun N E v => iff_of_eq (congrArg₂ (PS E b) rfl rfl)
    refine hc.imp (hb.imp (Un.all ?_))
    refine Un.imp ?_ (Un.imp ((Un.mem 0 (Fin.natAdd K (1 : Fin 2)).succ).cg fun N E v => Iff.rfl) ((Un.mem 0 (Fin.natAdd K (0 : Fin 2)).succ).cg fun N E v => Iff.rfl))
    exact ((un_ps c.hd).sb (Fin.cons 0 fun i => (Fin.castAdd 2 i).succ)).cg fun N E v => iff_of_eq (congrArg₂ (PS E c.hd) rfl rfl)
  have h2 : Un 2 fun N E v => Fw E P (v 0) (v 1) := un_lst (R := fun c N E v => ∀ e, Fw1 E (v 0) (v 1) c e) P fun c _ => h1 c
  unfold Dv; un [h2]

/-! ## Correctness over `Hf` -/
noncomputable section
theorem hf_em : ∃ x : Hf, ∀ y, ¬ Ef y x := by obtain ⟨x, hx⟩ := ef_fin finite_empty; exact ⟨x, fun y hy => (hx y).1 hy⟩
theorem hf_up (x y : Hf) : ∃ s, Up Ef s x y := by obtain ⟨s, hs⟩ := ef_fin (Set.toFinite {x, y}); exact ⟨s, fun u => by simpa using hs u⟩
def cB : BT → Hf
  | .lf => hf_em.choose
  | .nd a b => (pr_ex hf_up (cB a) (cB b)).choose
theorem cB_lf (y : Hf) : ¬ Ef y (cB .lf) := hf_em.choose_spec y
theorem cB_nd (a b : BT) : Pr Ef (cB (.nd a b)) (cB a) (cB b) := (pr_ex hf_up (cB a) (cB b)).choose_spec
theorem cB_inj : ∀ {a b : BT}, cB a = cB b → a = b := by
  intro a
  have ne : ∀ {a b : BT}, cB .lf ≠ cB (.nd a b) := fun {a b} h => by obtain ⟨t, ht, _⟩ := (cB_nd a b).mem; rw [← h] at ht; exact cB_lf t ht
  induction a with
  | lf => intro b h; cases b with | lf => rfl | nd _ _ => exact absurd h ne
  | nd a b h1 h2 =>
    intro c h
    cases c with
    | lf => exact absurd h.symm ne
    | nd c d => have h3 := cB_nd a b; rw [h] at h3; obtain ⟨h4, h5⟩ := h3.inj (cB_nd c d); rw [h1 h4, h2 h5]
theorem emp {y : Hf} (h : ∀ x, ¬ Ef x y) : y = cB .lf := ef_ext _ _ fun z => ⟨fun h1 => absurd h1 (h z), fun h1 => absurd h1 (cB_lf z)⟩
theorem isC_iff {y : Hf} : IsC Ef y ↔ ∃ b, y = cB b := by
  constructor
  · rintro ⟨U, hy, h⟩
    obtain ⟨S, hS⟩ := ef_fin (S := {z | Ef z U ∧ ∃ b, z = cB b}) ((show {z | Ef z U}.Finite from by
      have := fin_el U; exact this).subset fun z hz => hz.1)
    refine ((hS y).1 (h S (fun z hz => ((hS z).1 hz).1) fun z hz h1 => (hS z).2 ⟨hz, ?_⟩)).2
    rcases h1 with h1 | ⟨a, b, ha, hb, h1⟩
    · exact ⟨.lf, emp h1⟩
    · obtain ⟨_, a, rfl⟩ := (hS a).1 ha
      obtain ⟨_, b, rfl⟩ := (hS b).1 hb
      exact ⟨.nd a b, h1.uniq ef_ext (cB_nd a b)⟩
  · rintro ⟨b, rfl⟩
    have key : ∀ b : BT, ∃ V : Set Hf, V.Finite ∧ cB b ∈ V ∧ ∀ (U : Set Hf), V ⊆ U → ∀ S, (∀ z, Ef z S → z ∈ U) →
        (∀ z ∈ U, ((∀ x, ¬ Ef x z) ∨ ∃ a b, Ef a S ∧ Ef b S ∧ Pr Ef z a b) → Ef z S) → Ef (cB b) S := by
      intro b
      induction b with
      | lf => exact ⟨{cB .lf}, finite_singleton _, rfl, fun U hU S _ h => h _ (hU rfl) (Or.inl cB_lf)⟩
      | nd a b h1 h2 =>
        obtain ⟨V, f1, _, h1⟩ := h1
        obtain ⟨W, f2, _, h2⟩ := h2
        refine ⟨insert (cB (.nd a b)) (V ∪ W), (f1.union f2).insert _, Or.inl rfl, fun U hU S hS h => ?_⟩
        exact h _ (hU (Or.inl rfl)) (Or.inr ⟨_, _, h1 U (fun z hz => hU (Or.inr (Or.inl hz))) S hS h, h2 U (fun z hz => hU (Or.inr (Or.inr hz))) S hS h, cB_nd a b⟩)
    obtain ⟨V, hf, hb, h⟩ := key b
    obtain ⟨U, hU⟩ := ef_fin hf
    exact ⟨U, (hU _).2 hb, fun S h1 h2 => h V subset_rfl S (fun z hz => (hU z).1 (h1 z hz)) fun z hz => h2 z ((hU z).2 hz)⟩
theorem ps_iff {K : ℕ} (σ : Fin K → BT) : ∀ (p : Pat K) (y : Hf), PS Ef p y (fun i => cB (σ i)) ↔ y = cB (p.sub σ)
  | .v i, y => Iff.rfl
  | .lf, y => ⟨emp, by rintro rfl; exact cB_lf⟩
  | .nd p q, y => by
    simp only [PS, ps_iff σ p, ps_iff σ q]
    exact ⟨fun ⟨a, b, h1, h2, h3⟩ => (h2 ▸ h1 ▸ h3).uniq ef_ext (cB_nd _ _), fun h => ⟨_, _, rfl, rfl, h ▸ cB_nd _ _⟩⟩
theorem dv_iff {K : ℕ} {P : List (Cla K)} {b : BT} : Dv Ef P (cB b) ↔ Der P b := by
  constructor
  · rintro ⟨U, hb, h⟩
    obtain ⟨S, hS⟩ := ef_fin (S := {z | Ef z U ∧ ∃ b, z = cB b ∧ Der P b}) ((show {z | Ef z U}.Finite from fin_el U).subset fun z hz => hz.1)
    obtain ⟨_, b', h1, h2⟩ := (hS _).1 (h S (fun z hz => ((hS z).1 hz).1) fun c hc e he hbd y hy hyU => (hS y).2 ⟨hyU, by
      choose σ hσ using fun i => isC_iff.1 (he i)
      obtain rfl : e = fun i => cB (σ i) := funext hσ
      refine ⟨_, (ps_iff σ _ _).1 hy, .mk c hc σ fun b hb => ?_⟩
      obtain ⟨y', h1, h2⟩ := hbd b hb
      obtain ⟨_, b', h3, h4⟩ := (hS y').1 h2
      rw [(ps_iff σ _ _).1 h1] at h3
      rwa [cB_inj h3]⟩)
    rwa [cB_inj h1]
  · intro h
    have key : ∃ V : Set Hf, V.Finite ∧ cB b ∈ V ∧ ∀ U : Hf, (∀ z ∈ V, Ef z U) → ∀ S, (∀ z, Ef z S → Ef z U) → Fw Ef P S U → Ef (cB b) S := by
      induction h with
      | mk c hc σ h ih =>
        have : ∃ V : Set Hf, V.Finite ∧ ∀ b ∈ c.bd, ∀ U : Hf, (∀ z ∈ V, Ef z U) → ∀ S, (∀ z, Ef z S → Ef z U) → Fw Ef P S U → Ef (cB (b.sub σ)) S := by
          clear h hc
          revert ih
          generalize c.bd = l
          induction l with
          | nil => exact fun _ => ⟨∅, finite_empty, fun b hb => by cases hb⟩
          | cons a l ihl =>
            intro ih
            obtain ⟨V, h1, _, h2⟩ := ih a List.mem_cons_self
            obtain ⟨W, h3, h4⟩ := ihl fun b hb => ih b (List.mem_cons_of_mem _ hb)
            refine ⟨V ∪ W, h1.union h3, fun b hb U hU => ?_⟩
            rcases List.mem_cons.1 hb with rfl | hb
            · exact h2 U fun z hz => hU z (Or.inl hz)
            · exact h4 b hb U fun z hz => hU z (Or.inr hz)
        obtain ⟨V, h1, h2⟩ := this
        refine ⟨insert (cB (c.hd.sub σ)) V, h1.insert _, Or.inl rfl, fun U hU S hS hF => ?_⟩
        exact hF c hc (fun i => cB (σ i)) (fun i => isC_iff.2 ⟨_, rfl⟩) (fun b hb => ⟨_, (ps_iff σ b _).2 rfl, h2 b hb U (fun z hz => hU z (Or.inr hz)) S hS hF⟩) _
          ((ps_iff σ _ _).2 rfl) (hU _ (Or.inl rfl))
    obtain ⟨V, hf, hb, h1⟩ := key
    obtain ⟨U, hU⟩ := ef_fin hf
    exact ⟨U, (hU _).2 hb, h1 U fun z hz => (hU z).2 hz⟩

/-! ## The formulas -/
/-- `R(v_0, …, v_{k-1})`: all are codes and `J(v)` is derivable. -/
def Rel {k K : ℕ} (P : List (Cla K)) (J : Pat k) {N : Type} (E : N → N → Prop) (v : Fin k → N) : Prop :=
  (∀ i, IsC E (v i)) ∧ ∃ y, PS E J y v ∧ Dv E P y
theorem un_rel {k K : ℕ} (P : List (Cla K)) (J : Pat k) : Un k fun N E v => Rel P J E v := by
  refine Un.and ((un_lst (R := fun (i : Fin k) N E w => IsC E (w i)) (List.finRange k) fun i _ => Un.s1 un_isC _).cg fun N E w => by simp) (Un.ex (Un.and ?_ ((un_dv P).s1 (0 : Fin (k + 1)))))
  exact un_ps J
theorem rel_iff {k K : ℕ} {P : List (Cla K)} {J : Pat k} {v : Fin k → Hf} : Rel P J Ef v ↔ ∃ σ : Fin k → BT, (v = fun i => cB (σ i)) ∧ Der P (J.sub σ) := by
  constructor
  · rintro ⟨h1, y, h2, h3⟩
    choose σ hσ using fun i => isC_iff.1 (h1 i)
    obtain rfl : v = fun i => cB (σ i) := funext hσ
    exact ⟨σ, rfl, by rw [(ps_iff σ _ _).1 h2] at h3; exact dv_iff.1 h3⟩
  · rintro ⟨σ, rfl, h⟩
    exact ⟨fun i => isC_iff.2 ⟨_, rfl⟩, _, (ps_iff σ _ _).2 rfl, dv_iff.2 h⟩
end
end ROCF.Lb

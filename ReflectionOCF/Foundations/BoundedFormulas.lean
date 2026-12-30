import ReflectionOCF.Foundations.Formulas

/-!
# Formulas with bounded quantifiers, and a completeness theorem by maximal consistent sets

`G n`: formulas in `{∈}` with bounded quantifiers as a primitive. `henkin`: if a notion `Prov` of finite sets of
sentences with parameters is closed under a few rules and does not prove `θ`, there is a countable structure
in which all provable sentences hold and `θ` fails. It is applied to infinitary derivability directly, so no finitary
proof calculus for `KP + Π_3`-reflection is needed.
-/
namespace ROCF
set_option linter.unusedVariables false

/-- Formulas; the quantifiers bind variable `0`. `ball i φ` is `∀ x ∈ v_i, φ`. -/
inductive G : ℕ → Type
  | mem {n : ℕ} (i j : Fin n) : G n
  | neg {n : ℕ} (φ : G n) : G n
  | and {n : ℕ} (φ ψ : G n) : G n
  | all {n : ℕ} (φ : G (n + 1)) : G n
  | ball {n : ℕ} (i : Fin n) (φ : G (n + 1)) : G n

namespace G
def SatG {M : Type*} (E : M → M → Prop) : {n : ℕ} → G n → (Fin n → M) → Prop
  | _, mem i j, e => E (e i) (e j)
  | _, neg φ, e => ¬ SatG E φ e
  | _, and φ ψ, e => SatG E φ e ∧ SatG E ψ e
  | _, all φ, e => ∀ x, SatG E φ (Fin.cons x e : Fin _ → M)
  | _, ball i φ, e => ∀ x, E x (e i) → SatG E φ (Fin.cons x e : Fin _ → M)

/-- No unbounded quantifiers. -/
def D0 : {n : ℕ} → G n → Prop
  | _, mem _ _ => True
  | _, neg φ => φ.D0
  | _, and φ ψ => φ.D0 ∧ ψ.D0
  | _, all _ => False
  | _, ball _ φ => φ.D0
def ex {n : ℕ} (φ : G (n + 1)) : G n := neg (all (neg φ))
def bex {n : ℕ} (i : Fin n) (φ : G (n + 1)) : G n := neg (ball i (neg φ))
def or {n : ℕ} (φ ψ : G n) : G n := neg (and (neg φ) (neg ψ))
def imp {n : ℕ} (φ ψ : G n) : G n := neg (and φ (neg ψ))
/-- `v_i = v_j` by extensionality. -/
def eq {n : ℕ} (i j : Fin n) : G n := and (ball i (mem 0 j.succ)) (ball j (mem 0 i.succ))
section
variable {M : Type*} {E : M → M → Prop} {n : ℕ} {e : Fin n → M}
@[simp] theorem sat_mem {i j : Fin n} : SatG E (mem i j) e ↔ E (e i) (e j) := Iff.rfl
@[simp] theorem sat_neg {φ : G n} : SatG E (neg φ) e ↔ ¬ SatG E φ e := Iff.rfl
@[simp] theorem sat_and {φ ψ : G n} : SatG E (and φ ψ) e ↔ SatG E φ e ∧ SatG E ψ e := Iff.rfl
@[simp] theorem sat_all {φ : G (n + 1)} : SatG E (all φ) e ↔ ∀ x, SatG E φ (Fin.cons x e : Fin _ → M) := Iff.rfl
@[simp] theorem sat_ball {i : Fin n} {φ : G (n + 1)} :
    SatG E (ball i φ) e ↔ ∀ x, E x (e i) → SatG E φ (Fin.cons x e : Fin _ → M) := Iff.rfl
@[simp] theorem sat_ex {φ : G (n + 1)} : SatG E (ex φ) e ↔ ∃ x, SatG E φ (Fin.cons x e : Fin _ → M) := by
  simp [ex]
@[simp] theorem sat_bex {i : Fin n} {φ : G (n + 1)} :
    SatG E (bex i φ) e ↔ ∃ x, E x (e i) ∧ SatG E φ (Fin.cons x e : Fin _ → M) := by simp [bex]
@[simp] theorem sat_or {φ ψ : G n} : SatG E (or φ ψ) e ↔ SatG E φ e ∨ SatG E ψ e := by simp [or]; tauto
@[simp] theorem sat_imp {φ ψ : G n} : SatG E (imp φ ψ) e ↔ (SatG E φ e → SatG E ψ e) := by simp [imp]
@[simp] theorem sat_eq {i j : Fin n} :
    SatG E (eq i j) e ↔ (∀ x, E x (e i) → E x (e j)) ∧ ∀ x, E x (e j) → E x (e i) := by simp [eq]
end

/-- Renaming variables. -/
def ren : {n m : ℕ} → (Fin n → Fin m) → G n → G m
  | _, _, f, mem i j => mem (f i) (f j)
  | _, _, f, neg φ => neg (φ.ren f)
  | _, _, f, and φ ψ => and (φ.ren f) (ψ.ren f)
  | _, _, f, all φ => all (φ.ren (Fin.cons 0 (Fin.succ ∘ f)))
  | _, _, f, ball i φ => ball (f i) (φ.ren (Fin.cons 0 (Fin.succ ∘ f)))
theorem cons_comp {M : Type*} {n m : ℕ} (f : Fin n → Fin m) (e : Fin m → M) (x : M) :
    (Fin.cons x e : Fin (m + 1) → M) ∘ (Fin.cons 0 (Fin.succ ∘ f) : Fin (n + 1) → Fin (m + 1)) = Fin.cons x (e ∘ f) := by
  funext i; refine Fin.cases rfl (fun i => ?_) i; simp
@[simp] theorem sat_ren {M : Type*} {E : M → M → Prop} : ∀ {n m : ℕ} (f : Fin n → Fin m) (φ : G n) (e : Fin m → M),
    SatG E (φ.ren f) e ↔ SatG E φ (e ∘ f)
  | _, _, f, mem i j, e => Iff.rfl
  | _, _, f, neg φ, e => not_congr (sat_ren f φ e)
  | _, _, f, and φ ψ, e => and_congr (sat_ren f φ e) (sat_ren f ψ e)
  | _, _, f, all φ, e => forall_congr' fun x => by rw [sat_ren, cons_comp]
  | _, _, f, ball i φ, e => forall_congr' fun x => imp_congr Iff.rfl (by rw [sat_ren, cons_comp])
theorem d0_ren : ∀ {n m : ℕ} (f : Fin n → Fin m) (φ : G n), φ.D0 → (φ.ren f).D0
  | _, _, f, mem i j, _ => trivial
  | _, _, f, neg φ, h => d0_ren f φ h
  | _, _, f, and φ ψ, h => ⟨d0_ren f φ h.1, d0_ren f ψ h.2⟩
  | _, _, f, ball i φ, h => d0_ren _ φ h

/-- A Gödel numbering. -/
def code : {n : ℕ} → G n → ℕ
  | _, mem i j => Nat.pair 0 (Nat.pair i j)
  | _, neg φ => Nat.pair 1 φ.code
  | _, and φ ψ => Nat.pair 2 (Nat.pair φ.code ψ.code)
  | _, all φ => Nat.pair 3 φ.code
  | _, ball i φ => Nat.pair 4 (Nat.pair i φ.code)
theorem code_inj : ∀ {n : ℕ} (φ ψ : G n), φ.code = ψ.code → φ = ψ := by
  intro n φ
  induction φ with
  | mem i j => intro ψ h; cases ψ <;> simp_all [code, Nat.pair_eq_pair, Fin.ext_iff]
  | neg φ ih =>
    intro ψ h; cases ψ <;> simp [code, Nat.pair_eq_pair] at h
    rw [ih _ h]
  | and φ χ ih1 ih2 =>
    intro ψ h; cases ψ <;> simp [code, Nat.pair_eq_pair] at h
    rw [ih1 _ h.1, ih2 _ h.2]
  | all φ ih =>
    intro ψ h; cases ψ <;> simp [code, Nat.pair_eq_pair] at h
    rw [ih _ h]
  | ball i φ ih =>
    intro ψ h; cases ψ <;> simp [code, Nat.pair_eq_pair, Fin.ext_iff] at h
    rename_i j ψ
    obtain rfl : i = j := Fin.ext h.1
    rw [ih _ h.2]
instance (n : ℕ) : Countable (G n) := ⟨⟨code, fun φ ψ h => code_inj φ ψ h⟩⟩
end G
open G

/-- Sentences: formulas with constants from `ℕ` for the variables. -/
def Sn : Type := Σ n : ℕ, G n × (Fin n → ℕ)
def Sn.mk {n : ℕ} (φ : G n) (v : Fin n → ℕ) : Sn := ⟨n, φ, v⟩
def Sn.neg (A : Sn) : Sn := Sn.mk (.neg A.2.1) A.2.2
instance : Countable Sn := inferInstanceAs (Countable (Σ n : ℕ, G n × (Fin n → ℕ)))
instance : Nonempty Sn := ⟨Sn.mk (.mem 0 0) (fun _ : Fin 1 => 0)⟩
/-- `m` bounds the constants of `A`. -/
def Sn.bd (A : Sn) (m : ℕ) : Prop := ∀ i, A.2.2 i < m

/-- What is used about provability. Finite sets are read disjunctively. -/
structure PS (Prov : Set Sn → Prop) : Prop where
  weak : ∀ {Γ Δ}, Γ ⊆ Δ → Prov Γ → Prov Δ
  cut : ∀ {Γ} (A : Sn), Prov (insert A Γ) → Prov (insert A.neg Γ) → Prov Γ
  em : ∀ A : Sn, Prov {A, A.neg}
  /-- atoms depend only on their two constants -/
  memC : ∀ {n m : ℕ} (i j : Fin n) (i' j' : Fin m) (v : Fin n → ℕ) (w : Fin m → ℕ), v i = w i' → v j = w j' →
    Prov {Sn.mk (.mem i j) v, Sn.mk (.neg (.mem i' j')) w}
  andI : ∀ {n} (φ ψ : G n) (v), Prov {Sn.mk (.and φ ψ) v, Sn.mk (.neg φ) v, Sn.mk (.neg ψ) v}
  andL : ∀ {n} (φ ψ : G n) (v), Prov {Sn.mk (.neg (.and φ ψ)) v, Sn.mk φ v}
  andR : ∀ {n} (φ ψ : G n) (v), Prov {Sn.mk (.neg (.and φ ψ)) v, Sn.mk ψ v}
  allE : ∀ {n} (φ : G (n + 1)) (v) (c : ℕ), Prov {Sn.mk (.neg (.all φ)) v, Sn.mk φ (Fin.cons c v)}
  ballE : ∀ {n} (i : Fin n) (φ : G (n + 1)) (v) (c : ℕ),
    Prov {Sn.mk (.neg (.ball i φ)) v, Sn.mk (.neg (.mem 0 i.succ)) (Fin.cons c v : Fin (n + 1) → ℕ), Sn.mk φ (Fin.cons c v)}
  allI : ∀ {Γ n} (φ : G (n + 1)) (v) (c : ℕ), 0 < c → (∀ A ∈ Γ, A.bd c) → (∀ i, v i < c) → Sn.mk (.all φ) v ∈ Γ →
    Prov (insert (Sn.mk φ (Fin.cons c v)) Γ) → Prov Γ
  ballI : ∀ {Γ n} (i : Fin n) (φ : G (n + 1)) (v) (c : ℕ), 0 < c → (∀ A ∈ Γ, A.bd c) → (∀ i, v i < c) →
    Sn.mk (.ball i φ) v ∈ Γ →
    Prov (insert (Sn.mk (.neg (.mem 0 i.succ)) (Fin.cons c v : Fin (n + 1) → ℕ)) (insert (Sn.mk φ (Fin.cons c v)) Γ)) → Prov Γ

section Henkin
open Classical
variable {Prov : Set Sn → Prop} (P : PS Prov)

/-- The next set: decide `A`, and add a counterexample if a universal sentence is refuted. -/
theorem PS.step (P : PS Prov) (Γ : Set Sn) (hf : Γ.Finite) (h : ¬ Prov Γ) (A : Sn) :
    ∃ Δ : Set Sn, Δ.Finite ∧ ¬ Prov Δ ∧ Γ ⊆ Δ ∧ (A ∈ Δ ∨ A.neg ∈ Δ) ∧
      (∀ n (φ : G (n + 1)) v, A = Sn.mk (.all φ) v → A ∈ Δ → ∃ c, Sn.mk φ (Fin.cons c v) ∈ Δ) ∧
      (∀ n (i : Fin n) (φ : G (n + 1)) v, A = Sn.mk (.ball i φ) v → A ∈ Δ →
        ∃ c, Sn.mk (.neg (.mem 0 i.succ)) (Fin.cons c v : Fin (n + 1) → ℕ) ∈ Δ ∧ Sn.mk φ (Fin.cons c v) ∈ Δ) := by
  by_cases h1 : Prov (insert A Γ)
  · have h2 : ¬ Prov (insert A.neg Γ) := fun h2 => h (P.cut A h1 h2)
    have h3 : A ∉ insert A.neg Γ := fun h3 => h2 (P.cut A (P.weak (Set.insert_subset_insert (Set.subset_insert _ _)) h1)
      (P.weak (Set.subset_insert _ _) (by exact absurd (P.weak (Set.insert_subset h3 (Set.subset_insert _ _)) h1) h2)))
    exact ⟨_, hf.insert _, h2, Set.subset_insert _ _, Or.inr (Or.inl rfl), fun _ _ _ _ h4 => absurd h4 h3,
      fun _ _ _ _ _ h4 => absurd h4 h3⟩
  · have hf' := hf.insert A
    obtain ⟨c, hc0, hc⟩ : ∃ c, 0 < c ∧ ∀ B ∈ insert A Γ, B.bd c := by
      have h5 : ∀ B : Sn, ∃ m, B.bd m := fun B =>
        ⟨(Finset.univ.sup B.2.2) + 1, fun i => Nat.lt_succ_of_le (Finset.le_sup (f := B.2.2) (Finset.mem_univ i))⟩
      choose m hm using h5
      refine ⟨(hf'.toFinset.sup m) + 1, Nat.succ_pos _, fun B hB i => ?_⟩
      exact (hm B i).trans_le ((Finset.le_sup (f := m) (hf'.mem_toFinset.2 hB)).trans (Nat.le_succ _))
    obtain ⟨n, φ, v⟩ := A
    have hv : ∀ i, v i < c := hc _ (Or.inl rfl)
    cases φ with
    | all φ =>
      refine ⟨insert (Sn.mk φ (Fin.cons c v)) (insert ⟨n, .all φ, v⟩ Γ), hf'.insert _,
        fun h2 => h1 (P.allI φ v c hc0 hc hv (Or.inl rfl) h2), (Set.subset_insert _ _).trans (Set.subset_insert _ _),
        Or.inl (Or.inr (Or.inl rfl)), ?_, ?_⟩
      · intro m ψ w e _
        obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
        obtain ⟨e1, rfl⟩ := Prod.mk_inj.1 (eq_of_heq e)
        injection e1 with _ e1; subst e1
        exact ⟨c, Or.inl rfl⟩
      · intro m i ψ w e _
        obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
        obtain ⟨e1, rfl⟩ := Prod.mk_inj.1 (eq_of_heq e)
        cases e1
    | ball i φ =>
      refine ⟨insert (Sn.mk (.neg (.mem 0 i.succ)) (Fin.cons c v : Fin (n + 1) → ℕ)) (insert (Sn.mk φ (Fin.cons c v)) (insert ⟨n, .ball i φ, v⟩ Γ)),
        (hf'.insert _).insert _,
        fun h2 => h1 (P.ballI i φ v c hc0 hc hv (Or.inl rfl) h2),
        ((Set.subset_insert _ _).trans (Set.subset_insert _ _)).trans (Set.subset_insert _ _),
        Or.inl (Or.inr (Or.inr (Or.inl rfl))), ?_, ?_⟩
      · intro m ψ w e _
        obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
        obtain ⟨e1, rfl⟩ := Prod.mk_inj.1 (eq_of_heq e)
        cases e1
      · intro m i ψ w e _
        obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
        obtain ⟨e1, rfl⟩ := Prod.mk_inj.1 (eq_of_heq e)
        injection e1 with _ e1 e2; subst e1; subst e2
        exact ⟨c, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    | mem i j =>
      refine ⟨_, hf', h1, Set.subset_insert _ _, Or.inl (Or.inl rfl), ?_, ?_⟩ <;>
      · intros; rename_i e _
        obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
        cases (Prod.mk_inj.1 (eq_of_heq e)).1
    | neg φ =>
      refine ⟨_, hf', h1, Set.subset_insert _ _, Or.inl (Or.inl rfl), ?_, ?_⟩ <;>
      · intros; rename_i e _
        obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
        cases (Prod.mk_inj.1 (eq_of_heq e)).1
    | and φ ψ =>
      refine ⟨_, hf', h1, Set.subset_insert _ _, Or.inl (Or.inl rfl), ?_, ?_⟩ <;>
      · intros; rename_i e _
        obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
        cases (Prod.mk_inj.1 (eq_of_heq e)).1

/-- **Completeness.** -/
theorem PS.henkin (P : PS Prov) {Γ0 : Set Sn} (hf0 : Γ0.Finite) (h0 : ¬ Prov Γ0) : ∃ E : ℕ → ℕ → Prop,
    (∀ Γ : Set Sn, Γ.Finite → Prov Γ → ∃ A ∈ Γ, SatG E A.2.1 A.2.2) ∧ ∀ {n} (φ : G n) v, Sn.mk φ v ∈ Γ0 → ¬ SatG E φ v := by
  obtain ⟨f, hf⟩ := exists_surjective_nat Sn
  choose! nx n1 n2 n3 n4 n5 n6 using P.step
  let s : ℕ → Set Sn := fun k => Nat.rec Γ0 (fun k Γ => nx Γ (f k)) k
  have hs : ∀ k, (s k).Finite ∧ ¬ Prov (s k) := by
    intro k
    induction k with
    | zero => exact ⟨hf0, h0⟩
    | succ k ih => exact ⟨n1 _ ih.1 ih.2 _, n2 _ ih.1 ih.2 _⟩
  have hm : ∀ {k l}, k ≤ l → s k ⊆ s l := by
    intro k l h
    induction h with
    | refl => exact subset_rfl
    | step _ ih => exact ih.trans (n3 _ (hs _).1 (hs _).2 _)
  let F : Set Sn := ⋃ k, s k
  have hF : ∀ {Δ : Set Sn}, Δ.Finite → Δ ⊆ F → ¬ Prov Δ := by
    intro Δ hΔ hsub hP
    have : ∃ k, Δ ⊆ s k := by
      induction Δ, hΔ using Set.Finite.induction_on with
      | empty => exact ⟨0, Set.empty_subset _⟩
      | @insert A Δ _ _ ih =>
        obtain ⟨k, hk⟩ : ∃ k, Δ ⊆ s k := by
          have hsub' := (Set.subset_insert A Δ).trans hsub
          clear hP
          rename_i hΔ' 
          revert hsub'
          refine Set.Finite.induction_on (motive := fun Δ _ => Δ ⊆ F → ∃ k, Δ ⊆ s k) Δ hΔ' (fun _ => ⟨0, Set.empty_subset _⟩) ?_
          intro A Δ _ _ ih h
          obtain ⟨k, hk⟩ := ih ((Set.subset_insert _ _).trans h)
          obtain ⟨l, hl⟩ := Set.mem_iUnion.1 (h (Or.inl rfl))
          exact ⟨max k l, Set.insert_subset (hm (le_max_right _ _) hl) (hk.trans (hm (le_max_left _ _)))⟩
        obtain ⟨l, hl⟩ := Set.mem_iUnion.1 (hsub (Or.inl rfl))
        exact ⟨max k l, Set.insert_subset (hm (le_max_right _ _) hl) (hk.trans (hm (le_max_left _ _)))⟩
    obtain ⟨k, hk⟩ := this
    exact (hs k).2 (P.weak hk hP)
  have dec : ∀ A : Sn, A ∈ F ∨ A.neg ∈ F := by
    intro A
    obtain ⟨k, rfl⟩ := hf A
    exact (n4 _ (hs k).1 (hs k).2 (f k)).imp (fun h => Set.mem_iUnion.2 ⟨k + 1, h⟩) fun h => Set.mem_iUnion.2 ⟨k + 1, h⟩
  have s1 : ∀ {A}, A ∈ F → ({A} : Set Sn) ⊆ F := fun h => Set.singleton_subset_iff.2 h
  have neg_iff : ∀ A : Sn, A.neg ∈ F ↔ A ∉ F := fun A =>
    ⟨fun h1 h2 => hF (Set.toFinite _) (Set.insert_subset h2 (s1 h1)) (P.em A), fun h => (dec A).resolve_left h⟩
  have wall : ∀ {n} (φ : G (n + 1)) v, Sn.mk (.all φ) v ∈ F → ∃ c, Sn.mk φ (Fin.cons c v) ∈ F := by
    intro n φ v h
    obtain ⟨k, hk⟩ := hf (Sn.mk (.all φ) v)
    have h1 : f k ∈ nx (s k) (f k) := (n4 _ (hs k).1 (hs k).2 (f k)).resolve_right fun h2 =>
      (neg_iff (f k)).1 (Set.mem_iUnion.2 ⟨k + 1, h2⟩) (hk ▸ h)
    obtain ⟨c, hc⟩ := n5 _ (hs k).1 (hs k).2 (f k) n φ v hk h1
    exact ⟨c, Set.mem_iUnion.2 ⟨k + 1, hc⟩⟩
  have wball : ∀ {n} (i : Fin n) (φ : G (n + 1)) v, Sn.mk (.ball i φ) v ∈ F → ∃ c,
      Sn.mk (.neg (.mem 0 i.succ)) (Fin.cons c v : Fin (n + 1) → ℕ) ∈ F ∧ Sn.mk φ (Fin.cons c v) ∈ F := by
    intro n i φ v h
    obtain ⟨k, hk⟩ := hf (Sn.mk (.ball i φ) v)
    have h1 : f k ∈ nx (s k) (f k) := (n4 _ (hs k).1 (hs k).2 (f k)).resolve_right fun h2 =>
      (neg_iff (f k)).1 (Set.mem_iUnion.2 ⟨k + 1, h2⟩) (hk ▸ h)
    obtain ⟨c, hc, hc'⟩ := n6 _ (hs k).1 (hs k).2 (f k) n i φ v hk h1
    exact ⟨c, Set.mem_iUnion.2 ⟨k + 1, hc⟩, Set.mem_iUnion.2 ⟨k + 1, hc'⟩⟩
  -- membership is read off from the maximal set; atoms only depend on the two constants
  let E : ℕ → ℕ → Prop := fun a b => ∀ (n : ℕ) (i j : Fin n) (v : Fin n → ℕ), v i = a → v j = b → Sn.mk (.mem i j) v ∉ F
  have hat : ∀ (n m : ℕ) (i j : Fin n) (i' j' : Fin m) (v : Fin n → ℕ) (w : Fin m → ℕ), v i = w i' → v j = w j' →
      Sn.mk (.mem i j) v ∈ F → Sn.mk (.mem i' j') w ∈ F := by
    intro n m i j i' j' v w h1 h2 h3
    by_contra h4
    exact hF (Set.toFinite _) (Set.insert_subset h3 (s1 ((neg_iff (Sn.mk (.mem i' j') w)).2 h4))) (P.memC i j i' j' v w h1 h2)
  have truth : ∀ {n} (φ : G n) v, SatG E φ v ↔ Sn.mk φ v ∉ F := by
    intro n φ
    induction φ with
    | @mem n i j =>
      intro v
      exact ⟨fun h => h n i j v rfl rfl, fun h m i' j' w h1 h2 h3 => h (hat _ _ _ _ _ _ _ _ h1 h2 h3)⟩
    | neg φ ih =>
      intro v
      rw [sat_neg, ih v, not_not]
      exact ⟨fun h h1 => (neg_iff (Sn.mk φ v)).1 h1 h, fun h => (dec (Sn.mk φ v)).resolve_right h⟩
    | and φ ψ ih1 ih2 =>
      intro v
      rw [sat_and, ih1 v, ih2 v]
      constructor
      · rintro ⟨h1, h2⟩ h3
        exact hF (Set.toFinite _) (Set.insert_subset h3 (Set.insert_subset ((neg_iff (Sn.mk φ v)).2 h1)
          (s1 ((neg_iff (Sn.mk ψ v)).2 h2)))) (P.andI φ ψ v)
      · intro h
        have h := (neg_iff (Sn.mk (.and φ ψ) v)).2 h
        exact ⟨fun h1 => hF (Set.toFinite _) (Set.insert_subset h (s1 h1)) (P.andL φ ψ v),
          fun h1 => hF (Set.toFinite _) (Set.insert_subset h (s1 h1)) (P.andR φ ψ v)⟩
    | all φ ih =>
      intro v
      constructor
      · intro h h1
        obtain ⟨c, hc⟩ := wall φ v h1
        exact (ih _).1 (h c) hc
      · intro h c
        have h := (neg_iff (Sn.mk (.all φ) v)).2 h
        exact (ih _).2 fun h1 => hF (Set.toFinite _) (Set.insert_subset h (s1 h1)) (P.allE φ v c)
    | @ball n i φ ih =>
      intro v
      constructor
      · intro h h1
        obtain ⟨c, hc, hc'⟩ := wball i φ v h1
        refine (ih _).1 (h c fun m i' j' w h2 h3 h4 => ?_) hc'
        exact (neg_iff (Sn.mk (.mem 0 i.succ) (Fin.cons c v : Fin (n + 1) → ℕ))).1 hc
          (hat _ _ _ _ _ _ _ _ (by simpa using h2) (by simpa using h3) h4)
      · intro h c hc
        have h := (neg_iff (Sn.mk (.ball i φ) v)).2 h
        have h2 := (neg_iff (Sn.mk (.mem 0 i.succ) (Fin.cons c v : Fin (n + 1) → ℕ))).2 (hc _ _ _ _ rfl rfl)
        exact (ih _).2 fun h1 => hF (Set.toFinite _) (Set.insert_subset h (Set.insert_subset h2 (s1 h1))) (P.ballE i φ v c)
  refine ⟨E, fun Γ hΓ h => ?_, fun φ v h h1 => ?_⟩
  · by_contra h1
    push_neg at h1
    refine hF hΓ (fun A hA => ?_) h
    by_contra h2
    exact h1 A hA ((truth A.2.1 A.2.2).2 h2)
  exact (truth φ v).1 h1 (Set.mem_iUnion.2 ⟨0, h⟩)
end Henkin
end ROCF

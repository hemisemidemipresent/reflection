import ReflectionOCF.UpperBound.Embedding.Base

/-!
# Ramified set theory over the ordinals `< ε_{K+1}` (all `N ≥ 3`): the structures `RLang` and `Link`

Terms are `L_α` and `[x ∈ L_α : φ(x)]`; sentences are built from `a ∈ b`, `a ∉ b` with `∧`, `∨` and bounded
quantifiers (de Bruijn indices, negation normal form). A quantifier over `L_π` is one with bound `L_π`, and
`A^{(κ,π)}` replaces the bound `L_π` by `L_κ`. Ranks are pairs (level, finite part), read as `ω^level # n`.

Differences from arXiv:1907.07611: for `a = L_α` the trivial conjunct `b ε L_α` is left out in instances, the level `0` is not
counted as a parameter, and the rank function is a variant of Buchholz's.
-/
namespace ROCF.ON
open Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
variable [BB]

mutual
inductive RT : Type
  | L (α : T3)
  | sep (α : T3) (φ : Fo)
inductive At : Type
  | var (i : ℕ)
  | tm (a : RT)
inductive Fo : Type
  | mem (a b : At)
  | nmem (a b : At)
  | and (A B : Fo)
  | or (A B : Fo)
  | ex (a : At) (B : Fo)
  | all (a : At) (B : Fo)
end

/-! ## Ranks as pairs -/

abbrev Pa := T3 ×ₗ ℕ
def pa (l : T3) (n : ℕ) : Pa := toLex (l, n)
def Pa.l (p : Pa) : T3 := (ofLex p).1
def Pa.n (p : Pa) : ℕ := (ofLex p).2
/-- `p + e`. -/
def sh (p : Pa) (e : ℕ) : Pa := pa p.l (p.n + e)

theorem pa_lt {p q : Pa} : p < q ↔ p.l < q.l ∨ p.l = q.l ∧ p.n < q.n := Prod.Lex.lt_iff
theorem pa_le {p q : Pa} : p ≤ q ↔ p.l < q.l ∨ p.l = q.l ∧ p.n ≤ q.n := Prod.Lex.le_iff
theorem sh_sh (p : Pa) (a b : ℕ) : sh (sh p a) b = sh p (a + b) := by
  show pa p.l (p.n + a + b) = pa p.l (p.n + (a + b)); rw [Nat.add_assoc]
theorem sh_l (p : Pa) (e : ℕ) : (sh p e).l = p.l := rfl
theorem sh_n (p : Pa) (e : ℕ) : (sh p e).n = p.n + e := rfl
theorem sh_lt {p q : Pa} (e : ℕ) : sh p e < sh q e ↔ p < q := by
  rw [pa_lt, pa_lt, sh_l, sh_l, sh_n, sh_n]
  constructor <;> rintro (h | ⟨h, h'⟩)
  exacts [Or.inl h, Or.inr ⟨h, by omega⟩, Or.inl h, Or.inr ⟨h, by omega⟩]
theorem sh_le {p q : Pa} (e : ℕ) : sh p e ≤ sh q e ↔ p ≤ q := by rw [← not_lt, ← not_lt, sh_lt]
theorem sh_max (p q : Pa) (e : ℕ) : sh (max p q) e = max (sh p e) (sh q e) := by
  rcases le_total p q with h | h
  · rw [max_eq_right h, max_eq_right ((sh_le e).2 h)]
  · rw [max_eq_left h, max_eq_left ((sh_le e).2 h)]
theorem sh_mono {p : Pa} {a b : ℕ} (h : a < b) : sh p a < sh p b := by
  rw [pa_lt]; exact Or.inr ⟨rfl, by rw [sh_n, sh_n]; omega⟩
theorem le_sh (p : Pa) (e : ℕ) : p ≤ sh p e := by
  rw [pa_le]; exact Or.inr ⟨rfl, by rw [sh_n]; omega⟩
theorem lt_sh {p : Pa} {e : ℕ} (h : 0 < e) : p < sh p e := by
  rw [pa_lt]; exact Or.inr ⟨rfl, by rw [sh_n]; omega⟩
theorem succ_le_pa {p q : Pa} (h : p < q) : sh p 1 ≤ q := by
  rw [pa_lt] at h; rw [pa_le, sh_l, sh_n]
  rcases h with h | ⟨h, h'⟩
  exacts [Or.inl h, Or.inr ⟨h, by omega⟩]
theorem lvl_lt {p q : Pa} (h : p.l < q.l) (e : ℕ) : sh p e < q := pa_lt.2 (Or.inl h)
theorem max_l (p q : Pa) : (max p q).l = max p.l q.l := by
  rcases le_total p q with h | h
  · rw [max_eq_right h, max_eq_right]
    rcases pa_le.1 h with h | ⟨h, _⟩
    exacts [h.le, h.le]
  · rw [max_eq_left h, max_eq_left]
    rcases pa_le.1 h with h | ⟨h, _⟩
    exacts [h.le, h.le]
theorem le_l {p q : Pa} (h : p ≤ q) : p.l ≤ q.l := by
  rcases pa_le.1 h with h | ⟨h, _⟩
  exacts [h.le, h.le]

/-- `ω^l # n`. -/
def em (p : Pa) : T3 := (fun x => ns3 x one3)^[p.n] (pw3 p.l).o
theorem iter_lt {p : P3} (hp : w0 < p) {x : T3} (hx : x < p.o) : ∀ n : ℕ, (fun x => ns3 x one3)^[n] x < p.o
  | 0 => hx
  | n + 1 => by rw [Function.iterate_succ_apply']; exact succ_lt (iter_lt hp hx n) hp
theorem iter_mono {x : T3} {m n : ℕ} (h : m < n) :
    (fun x => ns3 x one3)^[m] x < (fun x => ns3 x one3)^[n] x := by
  induction h with
  | refl => rw [Function.iterate_succ_apply']; exact lt_one3 _
  | step _ ih => rw [Function.iterate_succ_apply' _ (_ : ℕ)]; exact ih.trans (lt_one3 _)
theorem em_lt {p q : Pa} (h : p < q) : em p < em q := by
  unfold em
  rcases pa_lt.1 h with h | ⟨h, h'⟩
  · have h1 := pw3_lt h
    have h2 : (pw3 q.l).o ≤ (fun x => ns3 x one3)^[q.n] (pw3 q.l).o := by
      rcases Nat.eq_zero_or_pos q.n with h3 | h3
      · rw [h3]; exact le_rfl
      · exact (iter_mono h3).le
    exact (iter_lt ((w0_le _).trans_lt h1) (o_lt.2 h1) _).trans_le h2
  · rw [h]; exact iter_mono h'
theorem em_le {p q : Pa} (h : p ≤ q) : em p ≤ em q := by
  rcases h.lt_or_eq with h | rfl
  exacts [(em_lt h).le, le_rfl]
theorem em_lt_iff {p q : Pa} : em p < em q ↔ p < q :=
  ⟨fun h => by by_contra h1; exact absurd (em_le (not_lt.1 h1)) (not_le.2 h), em_lt⟩
theorem l_le_em (p : Pa) : p.l ≤ em p := by
  refine (le_pw3 _).trans ?_
  unfold em
  rcases Nat.eq_zero_or_pos p.n with h | h
  · rw [h]; exact le_rfl
  · exact (iter_mono h).le
theorem em_cd {κ : T3} (hκ : Cd3 κ) (p : Pa) : em p < κ ↔ p.l < κ := by
  refine ⟨(l_le_em p).trans_lt, fun h => ?_⟩
  exact iter_lt (p := hκ.toP) (w0_lt hκ) (o_lt.2 (pw3_lt_cd (p := hκ.toP) hκ h)) _
theorem em_mem {γ : T3} {X : Set T3} {p : Pa} (h : p.l ∈ HT γ X) : em p ∈ HT γ X := by
  unfold em
  generalize p.n = n
  induction n with
  | zero => exact HT_o.2 (pw3_mem.2 h)
  | succ n ih => rw [Function.iterate_succ_apply']; exact HT_ns.2 ⟨ih, HT_one⟩
theorem cd_pos {κ : T3} (h : Cd3 κ) : T3.zero < κ := zero_lt_o h.toP

/-! ## Levels, parameters, ranks -/

def RT.lv : RT → T3
  | .L α => α
  | .sep α _ => α

mutual
/-- Ordinal parameters other than `0`. -/
def RT.k : RT → Set T3
  | .L α => {x | x = α ∧ x ≠ T3.zero}
  | .sep α φ => {x | x = α ∧ x ≠ T3.zero} ∪ φ.k
def At.k : At → Set T3
  | .var _ => ∅
  | .tm a => a.k
def Fo.k : Fo → Set T3
  | .mem a b => a.k ∪ b.k
  | .nmem a b => a.k ∪ b.k
  | .and A B => A.k ∪ B.k
  | .or A B => A.k ∪ B.k
  | .ex a B => a.k ∪ B.k
  | .all a B => a.k ∪ B.k
end
mutual
def RT.r : RT → Pa
  | .L α => pa α 0
  | .sep α φ => max (pa α 0) (sh φ.r 1)
def At.r : At → Pa
  | .var _ => pa T3.zero 0
  | .tm a => a.r
def Fo.r : Fo → Pa
  | .mem a b => max (sh a.r 6) (sh b.r 1)
  | .nmem a b => max (sh a.r 6) (sh b.r 1)
  | .and A B => sh (max A.r B.r) 1
  | .or A B => sh (max A.r B.r) 1
  | .ex a B => sh (max a.r B.r) 2
  | .all a B => sh (max a.r B.r) 2
end

/-- Replacing the variable `d` by a closed term. -/
def At.inst (d : ℕ) (c : RT) : At → At
  | .var i => if i = d then .tm c else if i < d then .var i else .var (i - 1)
  | .tm a => .tm a
def Fo.inst (c : RT) : ℕ → Fo → Fo
  | d, .mem a b => .mem (a.inst d c) (b.inst d c)
  | d, .nmem a b => .nmem (a.inst d c) (b.inst d c)
  | d, .and A B => .and (A.inst c d) (B.inst c d)
  | d, .or A B => .or (A.inst c d) (B.inst c d)
  | d, .ex a B => .ex (a.inst d c) (B.inst c (d + 1))
  | d, .all a B => .all (a.inst d c) (B.inst c (d + 1))
def Fo.neg : Fo → Fo
  | .mem a b => .nmem a b
  | .nmem a b => .mem a b
  | .and A B => .or A.neg B.neg
  | .or A B => .and A.neg B.neg
  | .ex a B => .all a B.neg
  | .all a B => .ex a B.neg

/-! ## Well-formedness -/

def At.sm (α : T3) : At → Prop
  | .var _ => True
  | .tm a => a.lv < α
/-- Terms occurring in `φ` have level `< α`, except that quantifiers may be bounded by `L_α`. -/
def Fo.sm (α : T3) : Fo → Prop
  | .mem a b => a.sm α ∧ b.sm α
  | .nmem a b => a.sm α ∧ b.sm α
  | .and A B => A.sm α ∧ B.sm α
  | .or A B => A.sm α ∧ B.sm α
  | .ex a B => (a.sm α ∨ a = .tm (.L α)) ∧ B.sm α
  | .all a B => (a.sm α ∨ a = .tm (.L α)) ∧ B.sm α
def At.cl (n : ℕ) : At → Prop
  | .var i => i < n
  | .tm _ => True
/-- Free variables are `< n`. -/
def Fo.cl : ℕ → Fo → Prop
  | n, .mem a b => a.cl n ∧ b.cl n
  | n, .nmem a b => a.cl n ∧ b.cl n
  | n, .and A B => A.cl n ∧ B.cl n
  | n, .or A B => A.cl n ∧ B.cl n
  | n, .ex a B => a.cl n ∧ B.cl (n + 1)
  | n, .all a B => a.cl n ∧ B.cl (n + 1)
mutual
/-- `[x ∈ L_α : φ(x)]` with `φ` a formula in `x` over `L_α`. -/
def RT.wf : RT → Prop
  | .L _ => True
  | .sep α φ => φ.wf ∧ φ.cl 1 ∧ φ.sm α
def At.wf : At → Prop
  | .var _ => True
  | .tm a => a.wf
def Fo.wf : Fo → Prop
  | .mem a b => a.wf ∧ b.wf
  | .nmem a b => a.wf ∧ b.wf
  | .and A B => A.wf ∧ B.wf
  | .or A B => A.wf ∧ B.wf
  | .ex a B => a.wf ∧ B.wf
  | .all a B => a.wf ∧ B.wf
end

theorem neg_negF : ∀ A : Fo, A.neg.neg = A
  | .mem _ _ => rfl
  | .nmem _ _ => rfl
  | .and A B => by simp only [Fo.neg, neg_negF A, neg_negF B]
  | .or A B => by simp only [Fo.neg, neg_negF A, neg_negF B]
  | .ex a B => by simp only [Fo.neg, neg_negF B]
  | .all a B => by simp only [Fo.neg, neg_negF B]
theorem neg_k : ∀ A : Fo, A.neg.k = A.k
  | .mem _ _ => rfl
  | .nmem _ _ => rfl
  | .and A B => by simp only [Fo.neg, Fo.k, neg_k A, neg_k B]
  | .or A B => by simp only [Fo.neg, Fo.k, neg_k A, neg_k B]
  | .ex a B => by simp only [Fo.neg, Fo.k, neg_k B]
  | .all a B => by simp only [Fo.neg, Fo.k, neg_k B]
theorem neg_r : ∀ A : Fo, A.neg.r = A.r
  | .mem _ _ => rfl
  | .nmem _ _ => rfl
  | .and A B => by simp only [Fo.neg, Fo.r, neg_r A, neg_r B]
  | .or A B => by simp only [Fo.neg, Fo.r, neg_r A, neg_r B]
  | .ex a B => by simp only [Fo.neg, Fo.r, neg_r B]
  | .all a B => by simp only [Fo.neg, Fo.r, neg_r B]
theorem neg_wf : ∀ A : Fo, A.neg.wf ↔ A.wf
  | .mem _ _ => Iff.rfl
  | .nmem _ _ => Iff.rfl
  | .and A B => by simp only [Fo.neg, Fo.wf, neg_wf A, neg_wf B]
  | .or A B => by simp only [Fo.neg, Fo.wf, neg_wf A, neg_wf B]
  | .ex a B => by simp only [Fo.neg, Fo.wf, neg_wf B]
  | .all a B => by simp only [Fo.neg, Fo.wf, neg_wf B]
theorem neg_cl : ∀ (A : Fo) (n : ℕ), A.neg.cl n ↔ A.cl n
  | .mem _ _, _ => Iff.rfl
  | .nmem _ _, _ => Iff.rfl
  | .and A B, n => by simp only [Fo.neg, Fo.cl, neg_cl A, neg_cl B]
  | .or A B, n => by simp only [Fo.neg, Fo.cl, neg_cl A, neg_cl B]
  | .ex a B, n => by simp only [Fo.neg, Fo.cl, neg_cl B]
  | .all a B, n => by simp only [Fo.neg, Fo.cl, neg_cl B]
theorem neg_inst (c : RT) : ∀ (A : Fo) (d : ℕ), A.neg.inst c d = (A.inst c d).neg
  | .mem _ _, _ => rfl
  | .nmem _ _, _ => rfl
  | .and A B, d => by simp only [Fo.neg, Fo.inst, neg_inst c A, neg_inst c B]
  | .or A B, d => by simp only [Fo.neg, Fo.inst, neg_inst c A, neg_inst c B]
  | .ex a B, d => by simp only [Fo.neg, Fo.inst, neg_inst c B]
  | .all a B, d => by simp only [Fo.neg, Fo.inst, neg_inst c B]

/-! ### Levels -/

theorem At.sm_l {α : T3} {a : At} (h : a.sm α ∨ a = .tm (.L α)) (h1 : ∀ b, a = .tm b → b.r.l ≤ b.lv) :
    a.r.l ≤ α := by
  cases a with
  | var _ => exact zero_le' _
  | tm b =>
    rcases h with h | h
    · exact (h1 b rfl).trans (le_of_lt h)
    · injection h with h; subst h; exact le_rfl

mutual
/-- The level part of the rank of a term is its level. -/
theorem RT.r_l : ∀ a : RT, a.wf → a.r.l = a.lv
  | .L _, _ => rfl
  | .sep α φ, h => by
    show (max (pa α 0) (sh φ.r 1)).l = α
    rw [max_l, sh_l]; exact max_eq_left (Fo.r_le φ α h.1 h.2.2)
theorem At.r_le : ∀ (a : At) (α : T3), a.wf → (a.sm α ∨ a = .tm (.L α)) → a.r.l ≤ α
  | .var _, α, _, _ => zero_le' α
  | .tm b, α, h, h1 => by
    show b.r.l ≤ α
    rw [RT.r_l b h]
    rcases h1 with h1 | h1
    · exact le_of_lt h1
    · injection h1 with h1; rw [h1]; exact le_rfl
theorem Fo.r_le : ∀ (φ : Fo) (α : T3), φ.wf → φ.sm α → φ.r.l ≤ α
  | .mem a b, α, h, h1 => by
    simp only [Fo.r, max_l, sh_l]
    exact max_le (At.r_le a α h.1 (Or.inl h1.1)) (At.r_le b α h.2 (Or.inl h1.2))
  | .nmem a b, α, h, h1 => by
    simp only [Fo.r, max_l, sh_l]
    exact max_le (At.r_le a α h.1 (Or.inl h1.1)) (At.r_le b α h.2 (Or.inl h1.2))
  | .and A B, α, h, h1 => by
    simp only [Fo.r, max_l, sh_l]; exact max_le (Fo.r_le A α h.1 h1.1) (Fo.r_le B α h.2 h1.2)
  | .or A B, α, h, h1 => by
    simp only [Fo.r, max_l, sh_l]; exact max_le (Fo.r_le A α h.1 h1.1) (Fo.r_le B α h.2 h1.2)
  | .ex a B, α, h, h1 => by
    simp only [Fo.r, max_l, sh_l]; exact max_le (At.r_le a α h.1 h1.1) (Fo.r_le B α h.2 h1.2)
  | .all a B, α, h, h1 => by
    simp only [Fo.r, max_l, sh_l]; exact max_le (At.r_le a α h.1 h1.1) (Fo.r_le B α h.2 h1.2)
end

/-- `x` is `0` or a parameter; all parameters are `≤` the level. -/
def KL (X : Set T3) (x : T3) : Prop := (x = T3.zero ∨ x ∈ X) ∧ ∀ y ∈ X, y ≤ x
theorem KL.max {X Y : Set T3} {x y : T3} (h : KL X x) (h' : KL Y y) : KL (X ∪ Y) (max x y) := by
  refine ⟨?_, ?_⟩
  · rcases le_total x y with h1 | h1
    · rw [max_eq_right h1]; exact h'.1.imp id Or.inr
    · rw [max_eq_left h1]; exact h.1.imp id Or.inl
  · rintro z (hz | hz)
    · exact (h.2 z hz).trans (le_max_left _ _)
    · exact (h'.2 z hz).trans (le_max_right _ _)
theorem KL.one (α : T3) : KL {x | x = α ∧ x ≠ T3.zero} α := by
  refine ⟨?_, fun y hy => hy.1.le⟩
  by_cases h : α = T3.zero
  · exact Or.inl h
  · exact Or.inr ⟨rfl, h⟩
mutual
theorem RT.kl : ∀ a : RT, KL a.k a.r.l
  | .L α => KL.one α
  | .sep α φ => by
    show KL _ (Max.max (pa α 0) (sh φ.r 1)).l
    rw [max_l, sh_l]; exact (KL.one α).max (Fo.kl φ)
theorem At.kl : ∀ a : At, KL a.k a.r.l
  | .var _ => ⟨Or.inl rfl, fun y hy => absurd hy id⟩
  | .tm a => RT.kl a
theorem Fo.kl : ∀ A : Fo, KL A.k A.r.l
  | .mem a b => by simp only [Fo.r, max_l, sh_l]; exact (At.kl a).max (At.kl b)
  | .nmem a b => by simp only [Fo.r, max_l, sh_l]; exact (At.kl a).max (At.kl b)
  | .and A B => by simp only [Fo.r, max_l, sh_l]; exact (Fo.kl A).max (Fo.kl B)
  | .or A B => by simp only [Fo.r, max_l, sh_l]; exact (Fo.kl A).max (Fo.kl B)
  | .ex a B => by simp only [Fo.r, max_l, sh_l]; exact (At.kl a).max (Fo.kl B)
  | .all a B => by simp only [Fo.r, max_l, sh_l]; exact (At.kl a).max (Fo.kl B)
end

/-! ### Ranks of instances -/

theorem At.inst_r {β : T3} {c : RT} (hc : c.r.l < β) (d : ℕ) (a : At) (m e : ℕ)
    (h : sh a.r e < pa β m) : sh (a.inst d c).r e < pa β m := by
  cases a with
  | tm a => exact h
  | var i =>
    simp only [At.inst]
    split_ifs
    · exact lvl_lt (q := pa β m) hc e
    · exact h
    · exact h
/-- Instances with terms of level `< β` keep the rank below `(β, m)`. -/
theorem Fo.inst_r {β : T3} {c : RT} (hc : c.r.l < β) (m : ℕ) : ∀ (A : Fo) (d e : ℕ),
    sh A.r e < pa β m → sh (A.inst c d).r e < pa β m
  | .mem a b, d, e, h => by
    simp only [Fo.r, Fo.inst, sh_max, sh_sh, max_lt_iff] at h ⊢
    exact ⟨a.inst_r hc d m _ h.1, b.inst_r hc d m _ h.2⟩
  | .nmem a b, d, e, h => by
    simp only [Fo.r, Fo.inst, sh_max, sh_sh, max_lt_iff] at h ⊢
    exact ⟨a.inst_r hc d m _ h.1, b.inst_r hc d m _ h.2⟩
  | .and A B, d, e, h => by
    simp only [Fo.r, Fo.inst, sh_max, sh_sh, max_lt_iff] at h ⊢
    exact ⟨Fo.inst_r hc m A d _ h.1, Fo.inst_r hc m B d _ h.2⟩
  | .or A B, d, e, h => by
    simp only [Fo.r, Fo.inst, sh_max, sh_sh, max_lt_iff] at h ⊢
    exact ⟨Fo.inst_r hc m A d _ h.1, Fo.inst_r hc m B d _ h.2⟩
  | .ex a B, d, e, h => by
    simp only [Fo.r, Fo.inst, sh_max, sh_sh, max_lt_iff] at h ⊢
    exact ⟨a.inst_r hc d m _ h.1, Fo.inst_r hc m B (d + 1) _ h.2⟩
  | .all a B, d, e, h => by
    simp only [Fo.r, Fo.inst, sh_max, sh_sh, max_lt_iff] at h ⊢
    exact ⟨a.inst_r hc d m _ h.1, Fo.inst_r hc m B (d + 1) _ h.2⟩
theorem inst_lt {c : RT} {A : Fo} {d : ℕ} {P : Pa} (hc : c.r.l < P.l) (h : A.r < P) : (A.inst c d).r < P := by
  have e0 : ∀ p : Pa, sh p 0 = p := fun p => rfl
  have := Fo.inst_r (β := P.l) hc P.n A d 0 h
  exact this

/-! ### Parameters and well-formedness of instances -/

theorem At.inst_k (d : ℕ) (c : RT) (a : At) : (a.inst d c).k ⊆ a.k ∪ c.k := by
  cases a with
  | tm a => exact subset_union_left
  | var i => simp only [At.inst]; split_ifs <;> first | exact subset_union_right | exact empty_subset _
theorem Fo.inst_k (c : RT) : ∀ (A : Fo) (d : ℕ), (A.inst c d).k ⊆ A.k ∪ c.k := by
  have u : ∀ {X Y X' Y' Z : Set T3}, X ⊆ X' ∪ Z → Y ⊆ Y' ∪ Z → X ∪ Y ⊆ X' ∪ Y' ∪ Z := by
    intro X Y X' Y' Z h1 h2 x hx
    rcases hx with hx | hx
    · exact (h1 hx).imp Or.inl id
    · exact (h2 hx).imp Or.inr id
  intro A
  induction A using Fo.rec (motive_1 := fun _ => True) (motive_2 := fun _ => True) with
  | L _ => trivial
  | sep _ _ _ => trivial
  | var _ => trivial
  | tm _ _ => trivial
  | mem a b _ _ => exact fun d => u (a.inst_k d c) (b.inst_k d c)
  | nmem a b _ _ => exact fun d => u (a.inst_k d c) (b.inst_k d c)
  | and A B h1 h2 => exact fun d => u (h1 d) (h2 d)
  | or A B h1 h2 => exact fun d => u (h1 d) (h2 d)
  | ex a B _ h => exact fun d => u (a.inst_k d c) (h (d + 1))
  | all a B _ h => exact fun d => u (a.inst_k d c) (h (d + 1))
theorem At.inst_wf {d : ℕ} {c : RT} {a : At} (hc : c.wf) (h : a.wf) : (a.inst d c).wf := by
  cases a with
  | tm a => exact h
  | var i => simp only [At.inst]; split_ifs <;> first | exact hc | trivial
theorem Fo.inst_wf {c : RT} (hc : c.wf) : ∀ (A : Fo) (d : ℕ), A.wf → (A.inst c d).wf
  | .mem _ _, d, h => ⟨At.inst_wf hc h.1, At.inst_wf hc h.2⟩
  | .nmem _ _, d, h => ⟨At.inst_wf hc h.1, At.inst_wf hc h.2⟩
  | .and A B, d, h => ⟨Fo.inst_wf hc A d h.1, Fo.inst_wf hc B d h.2⟩
  | .or A B, d, h => ⟨Fo.inst_wf hc A d h.1, Fo.inst_wf hc B d h.2⟩
  | .ex _ B, d, h => ⟨At.inst_wf hc h.1, Fo.inst_wf hc B (d + 1) h.2⟩
  | .all _ B, d, h => ⟨At.inst_wf hc h.1, Fo.inst_wf hc B (d + 1) h.2⟩
theorem At.inst_cl {d : ℕ} {c : RT} {a : At} (h : a.cl (d + 1)) : (a.inst d c).cl d := by
  cases a with
  | tm a => trivial
  | var i =>
    have h' : i < d + 1 := h
    simp only [At.inst]
    split_ifs with h1 h2
    · trivial
    · exact h2
    · omega
theorem Fo.inst_cl (c : RT) : ∀ (A : Fo) (d : ℕ), A.cl (d + 1) → (A.inst c d).cl d
  | .mem _ _, d, h => ⟨At.inst_cl h.1, At.inst_cl h.2⟩
  | .nmem _ _, d, h => ⟨At.inst_cl h.1, At.inst_cl h.2⟩
  | .and A B, d, h => ⟨Fo.inst_cl c A d h.1, Fo.inst_cl c B d h.2⟩
  | .or A B, d, h => ⟨Fo.inst_cl c A d h.1, Fo.inst_cl c B d h.2⟩
  | .ex _ B, d, h => ⟨At.inst_cl h.1, Fo.inst_cl c B (d + 1) h.2⟩
  | .all _ B, d, h => ⟨At.inst_cl h.1, Fo.inst_cl c B (d + 1) h.2⟩

/-! ## Relativization -/

open Classical in
def At.rel (κ π : T3) (a : At) : At := if a = .tm (.L π) then .tm (.L κ) else a
/-- `A^{(κ,π)}`. -/
def Fo.rel (κ π : T3) : Fo → Fo
  | .mem a b => .mem a b
  | .nmem a b => .nmem a b
  | .and A B => .and (A.rel κ π) (B.rel κ π)
  | .or A B => .or (A.rel κ π) (B.rel κ π)
  | .ex a B => .ex (a.rel κ π) (B.rel κ π)
  | .all a B => .all (a.rel κ π) (B.rel κ π)

theorem At.rel_pos (κ π : T3) : (At.tm (.L π)).rel κ π = .tm (.L κ) := by simp [At.rel]
theorem At.rel_ne {κ π : T3} {a : At} (h : a ≠ .tm (.L π)) : a.rel κ π = a := by simp [At.rel, h]
theorem At.ne_of_lt {π : T3} {a : At} (h : a.r.l < π) : a ≠ .tm (.L π) := by
  rintro rfl; exact lt_irrefl _ h

theorem rel_negF (κ π : T3) : ∀ A : Fo, A.neg.rel κ π = (A.rel κ π).neg
  | .mem _ _ => rfl
  | .nmem _ _ => rfl
  | .and A B => by simp only [Fo.neg, Fo.rel, rel_negF κ π A, rel_negF κ π B]
  | .or A B => by simp only [Fo.neg, Fo.rel, rel_negF κ π A, rel_negF κ π B]
  | .ex a B => by simp only [Fo.neg, Fo.rel, rel_negF κ π B]
  | .all a B => by simp only [Fo.neg, Fo.rel, rel_negF κ π B]
theorem rel_loF {κ π : T3} : ∀ A : Fo, A.r.l < π → A.rel κ π = A
  | .mem _ _, _ => rfl
  | .nmem _ _, _ => rfl
  | .and A B, h => by
    simp only [Fo.r, max_l, sh_l, max_lt_iff] at h
    simp only [Fo.rel, rel_loF A h.1, rel_loF B h.2]
  | .or A B, h => by
    simp only [Fo.r, max_l, sh_l, max_lt_iff] at h
    simp only [Fo.rel, rel_loF A h.1, rel_loF B h.2]
  | .ex a B, h => by
    simp only [Fo.r, max_l, sh_l, max_lt_iff] at h
    simp only [Fo.rel, rel_loF B h.2, At.rel_ne (At.ne_of_lt h.1)]
  | .all a B, h => by
    simp only [Fo.r, max_l, sh_l, max_lt_iff] at h
    simp only [Fo.rel, rel_loF B h.2, At.rel_ne (At.ne_of_lt h.1)]
theorem At.rel_wf {κ π : T3} {a : At} (h : a.wf) : (a.rel κ π).wf := by
  unfold At.rel; split_ifs; exacts [trivial, h]
theorem At.rel_cl {κ π : T3} {a : At} {n : ℕ} (h : a.cl n) : (a.rel κ π).cl n := by
  unfold At.rel; split_ifs; exacts [trivial, h]
theorem rel_wf (κ π : T3) : ∀ A : Fo, A.wf → (A.rel κ π).wf
  | .mem _ _, h => h
  | .nmem _ _, h => h
  | .and A B, h => ⟨rel_wf κ π A h.1, rel_wf κ π B h.2⟩
  | .or A B, h => ⟨rel_wf κ π A h.1, rel_wf κ π B h.2⟩
  | .ex a B, h => ⟨At.rel_wf h.1, rel_wf κ π B h.2⟩
  | .all a B, h => ⟨At.rel_wf h.1, rel_wf κ π B h.2⟩
theorem rel_cl (κ π : T3) : ∀ (A : Fo) (n : ℕ), A.cl n → (A.rel κ π).cl n
  | .mem _ _, _, h => h
  | .nmem _ _, _, h => h
  | .and A B, n, h => ⟨rel_cl κ π A n h.1, rel_cl κ π B n h.2⟩
  | .or A B, n, h => ⟨rel_cl κ π A n h.1, rel_cl κ π B n h.2⟩
  | .ex a B, n, h => ⟨At.rel_cl h.1, rel_cl κ π B (n + 1) h.2⟩
  | .all a B, n, h => ⟨At.rel_cl h.1, rel_cl κ π B (n + 1) h.2⟩
theorem At.rel_inst {κ π : T3} {c : RT} (hc : c ≠ .L π) (d : ℕ) (a : At) :
    (a.rel κ π).inst d c = (a.inst d c).rel κ π := by
  cases a with
  | tm a =>
    show (At.rel κ π (.tm a)).inst d c = At.rel κ π (.tm a)
    unfold At.rel; split_ifs <;> rfl
  | var i =>
    rw [At.rel_ne (by intro h; cases h)]
    refine (At.rel_ne ?_).symm
    simp only [At.inst]
    split_ifs
    · intro h; injection h with h; exact hc h
    · intro h; cases h
    · intro h; cases h
theorem rel_inst {κ π : T3} {c : RT} (hc : c ≠ .L π) : ∀ (A : Fo) (d : ℕ),
    (A.rel κ π).inst c d = (A.inst c d).rel κ π
  | .mem _ _, _ => rfl
  | .nmem _ _, _ => rfl
  | .and A B, d => by simp only [Fo.rel, Fo.inst, rel_inst hc A, rel_inst hc B]
  | .or A B, d => by simp only [Fo.rel, Fo.inst, rel_inst hc A, rel_inst hc B]
  | .ex a B, d => by simp only [Fo.rel, Fo.inst, rel_inst hc B, At.rel_inst hc]
  | .all a B, d => by simp only [Fo.rel, Fo.inst, rel_inst hc B, At.rel_inst hc]
theorem At.rel_rel {ρ κ π : T3} {a : At} (hκ : κ ≠ T3.zero) (h : κ ∉ a.k) :
    (a.rel κ π).rel ρ κ = a.rel ρ π := by
  by_cases h1 : a = .tm (.L π)
  · subst h1; rw [At.rel_pos, At.rel_pos, At.rel_pos]
  · rw [At.rel_ne h1, At.rel_ne h1]
    refine At.rel_ne ?_
    rintro rfl; exact h ⟨rfl, hκ⟩
theorem rel_relF {ρ κ π : T3} (hκ : κ ≠ T3.zero) : ∀ A : Fo, κ ∉ A.k →
    (A.rel κ π).rel ρ κ = A.rel ρ π
  | .mem _ _, _ => rfl
  | .nmem _ _, _ => rfl
  | .and A B, h => by
    simp only [Fo.rel, rel_relF hκ A fun h1 => h (Or.inl h1), rel_relF hκ B fun h1 => h (Or.inr h1)]
  | .or A B, h => by
    simp only [Fo.rel, rel_relF hκ A fun h1 => h (Or.inl h1), rel_relF hκ B fun h1 => h (Or.inr h1)]
  | .ex a B, h => by
    simp only [Fo.rel, At.rel_rel hκ fun h1 => h (Or.inl h1), rel_relF hκ B fun h1 => h (Or.inr h1)]
  | .all a B, h => by
    simp only [Fo.rel, At.rel_rel hκ fun h1 => h (Or.inl h1), rel_relF hκ B fun h1 => h (Or.inr h1)]
end
end ROCF.ON

import ReflectionOCF.Foundations.BoundedFormulas

/-!
# The axioms of `KP + Π_N`-reflection used in the embedding, as formulas with bounded quantifiers
-/
namespace ROCF
namespace G
/-- falsity, truth -/
def ff {n : ℕ} : G (n + 1) := and (mem 0 0) (neg (mem 0 0))
def tt {n : ℕ} : G (n + 1) := neg ff
def andL {n : ℕ} : List (G (n + 1)) → G (n + 1)
  | [] => tt
  | φ :: l => and φ (andL l)
/-- skipping variable `1` -/
def sk {n : ℕ} : Fin (n + 1) → Fin (n + 2) := Fin.cons 0 (Fin.succ ∘ Fin.succ)
/-- `∀ x ((∀ y ∈ x) φ(y) → φ(x))` -/
def prog {n : ℕ} (φ : G (n + 1)) : G n := all (imp (ball 0 (φ.ren sk)) φ)
/-- `v_0` is transitive, closed under unordered pairs and supersets of unions, binary unions, and contains the empty set. -/
def tr1 : G 1 := ball 0 (ball 0 (mem 0 2))
def pr1 : G 1 := ball 0 (ball 1 (bex 2 (and (and (mem 2 0) (mem 1 0)) (ball 0 (or (eq 0 3) (eq 0 2))))))
def un1 : G 1 := ball 0 (bex 1 (ball 1 (ball 0 (mem 0 2))))
def em1 : G 1 := bex 0 (ball 0 ff)
def un2 : G 1 := ball 0 (ball 1 (bex 2 (and (and (ball 2 (mem 0 1)) (ball 1 (mem 0 1))) (ball 0 (or (mem 0 3) (mem 0 2))))))
def chi : G 1 := and tr1 (and pr1 (and un1 (and em1 un2)))
/-- `v_0 = {x ∈ v_1 : ψ(x, v_1, p)}` -/
def sB {n : ℕ} (ψ : G (n + 2)) : G (n + 2) := and (ball 0 (and (mem 0 2) (ψ.ren sk))) (ball 1 (imp (ψ.ren sk) (mem 0 1)))
/-- `∀ p_1, …, p_n ∈ c θ(p, c)`; the class `c` is the last variable. -/
def allP : (n : ℕ) → G (n + 1) → G 1
  | 0, θ => θ
  | n + 1, θ => allP n (ball (Fin.last n) θ)
theorem sat_andL {M : Type*} {E : M → M → Prop} {n : ℕ} {e : Fin (n + 1) → M} : ∀ {l : List (G (n + 1))},
    SatG E (andL l) e ↔ ∀ φ ∈ l, SatG E φ e
  | [] => by simp [andL, tt, ff]
  | φ :: l => by simp [andL, sat_andL (l := l)]
/-- all parameters lie in `v_0` -/
def inZ {n : ℕ} : G (n + 1) := andL (List.ofFn fun i : Fin n => mem i.succ 0)
def s3 {n : ℕ} : Fin (n + 3) → Fin (n + 4) := Fin.cons 0 (Fin.succ ∘ Fin.cons 0 (Fin.succ ∘ Fin.cons 0 (Fin.succ ∘ Fin.succ)))
def s2 {n : ℕ} : Fin (n + 2) → Fin (n + 3) := Fin.cons 0 (Fin.succ ∘ Fin.cons 0 (Fin.succ ∘ Fin.succ))
def rl3 {n : ℕ} (ψ : G (n + 3)) : G (n + 1) := ball 0 (bex 1 (ball 2 (ψ.ren s3)))
/-- strict `Π_2` over the last variable `c`, for `ψ(y, x, p)`; the second conjunct is true and mentions all parameters -/
def cov {n : ℕ} (ψ : G (n + 2)) : G (n + 2) := and ψ (andL (List.ofFn fun i : Fin n => imp (mem i.succ.succ i.succ.succ) (mem i.succ.succ i.succ.succ)))
def F2 {n : ℕ} (ψ : G (n + 2)) : G (n + 1) := ball (Fin.last n) (bex (Fin.last (n + 1)) ((cov ψ).ren Fin.castSucc))
def rl2 {n : ℕ} (ψ : G (n + 2)) : G (n + 1) := ball 0 (bex 1 ((cov ψ).ren s2))
def rf2 {n : ℕ} (ψ : G (n + 2)) : G (n + 1) := imp (F2 ψ) (bex (Fin.last n) (and (tr1.ren fun _ => 0)
  (and (inZ.ren (Fin.cons 0 (Fin.succ ∘ Fin.castSucc))) ((rl2 ψ).ren (Fin.cons 0 (Fin.succ ∘ Fin.castSucc))))))
/-- separation inside `c` -/
def sepc {k : ℕ} (ψ : G (k + 2)) : G (k + 2) := bex (Fin.last (k + 1)) ((sB ψ).ren (Fin.cons 0 (Fin.succ ∘ Fin.castSucc)))
end G
namespace G
/-- `∃ z (z closed, x ∈ z, y ∈ z)` -/
def pairS : G 2 := .ex (.and (G.chi.ren fun _ => 0) (.and (.mem 1 0) (.mem 2 0)))
end G
end ROCF

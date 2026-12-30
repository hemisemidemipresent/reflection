import ReflectionOCF.LowerBound.WellOrdering.Main

/-!
# The facts about terms as first-order statements

`Fg R L n`: the facts `Fc` for a structure `(C, R)` whose elements are all terms, without the induction principle.
-/
namespace ROCF.Ln
set_option linter.unusedVariables false

structure Fg {C : Type} (R : Rl C) (L n : ℕ) : Prop where
  tr : ∀ {x y z}, R.lt x y → R.lt y z → R.lt x z
  irr : ∀ {x}, ¬ R.lt x x
  tot : ∀ {x y}, R.lt x y ∨ x = y ∨ R.lt y x
  KV : ∀ {t d}, R.K t d → R.V t ∧ R.V d ∧ R.lt d t ∧ R.Sm d t
  crM : ∀ {θ c d0}, R.Cr θ c d0 → ∃ m, R.Cr θ c m ∧ ∀ d, R.Cr θ c d → leR R d m
  Bt1 : ∀ {t s}, R.Bt t s → R.V t ∧ R.V s ∧ R.lt s t
  BtT : ∀ {t s u}, R.Bt t s → R.lt s u → leR R u t → R.V u → R.Bt u s
  climb : ∀ {t η}, R.V t → R.V η → R.lt t η → R.Bl t η ∨ ∃ τ, leR R t τ ∧ R.Bt η τ ∧ ∀ d, R.K τ d → R.K t d
  crV : ∀ {θ c d}, R.Cr θ c d → R.V d ∧ R.lt d θ
  cr9 : ∀ {η t e}, R.V t → leR R η t → R.Cr η t e → ∃ d, R.K t d ∧ ((d = e ∧ R.lt e η) ∨ (leR R η d ∧ R.Cr η d e))
  dgE : ∀ {γ}, R.V γ → ∃ ζ, R.dg γ ζ
  dg1 : ∀ {γ ζ ζ'}, R.dg γ ζ → R.dg γ ζ' → ζ = ζ'
  dgB : ∀ {γ ζ}, R.dg γ ζ → R.Bd n ζ ∧ ∀ c, R.Cm ζ c → R.ar γ c
  CmV : ∀ {x d}, R.Cm x d → R.V d
  CmS : ∀ {d c}, R.V d → R.Cm d c → c = d
  Cmax : ∀ {x d0}, R.Cm x d0 → ∃ m, R.Cm x m ∧ ∀ d, R.Cm x d → leR R d m
  CmLe : ∀ {x y d}, R.lt x R.kk → leR R y x → R.Cm y d → ∃ m, R.Cm x m ∧ leR R d m
  Vk : ∀ {x}, R.V x → R.lt x R.kk
  arV : ∀ {v c}, R.ar v c → R.V v ∧ R.V c ∧ R.Sm c v
  Kar : ∀ {v d}, R.K v d → ∃ c, R.ar v c ∧ (c = d ∨ (leR R v c ∧ R.Cr v c d))
  stE : ∀ {v}, R.V v → R.Nx v ∨ ∃ a, R.st v a
  stB : ∀ {v a}, R.st v a → R.V v ∧ R.Bd n a ∧ ∀ c, R.Cm a c → R.ar v c
  st1 : ∀ {v a a'}, R.st v a → R.st v a' → a = a'
  NxV : ∀ {v}, R.Nx v → R.V v
  stN : ∀ {v a}, R.Nx v → ¬ R.st v a
  NxK : ∀ {v c}, R.Nx v → R.ar v c → R.K v c
  NxB : ∀ {v s}, R.Nx v → R.Bt v s → ∃ δ, R.K v δ ∧ leR R s δ
  tri : ∀ {v s a b}, R.Bt v s → R.st v a → R.st s b → R.lt b a ∨ (b = a ∧ ∃ ξ ν, R.dg s ξ ∧ R.dg v ν ∧ R.lt ξ ν) ∨ ∃ δ, R.K v δ ∧ leR R s δ
  sc1 : ∀ {s c}, R.ar s c → R.K s c ∨ R.Sc s c
  sc2 : ∀ {s c c'}, R.Sc s c → R.ar c c' → R.K s c' ∨ R.Sc s c'
  sc3 : ∀ {s c}, R.Sc s c → R.V c ∧ ∀ b e, R.st s b → R.st c e → R.lt e b
  scN : ∀ {s c}, R.Nx s → ¬ R.Sc s c
  z0l : ∀ {x}, ¬ R.lt x R.z0
  SnT : ∀ {y e z}, R.Sn y e z → R.lt y z ∧ R.Sm y z ∧ ∀ d, R.Cm y d ∨ R.Cm e d → R.Cm z d
  dec : ∀ {x}, x ≠ R.z0 → ∃ y e, R.Sn y e x
  mid : ∀ {y e z x}, R.Sn y e z → R.lt y x → R.lt x z → ∃ x' e', R.Sn x' e' x ∧ R.lt e' e ∧ leR R y x'
  LEs : ∀ {y e' x e}, R.Sn y e' x → R.LE x e → leR R e' e ∧ R.LE y e
  lead : ∀ {x}, x ≠ R.z0 → ∃ e, R.LE x e ∧ leR R e x ∧ (∀ d, R.Cm e d → R.Cm x d) ∧ (R.V e ∧ R.Cm x e ∨ e = R.kk ∨ R.Sm e x)
  Bd0 : ∀ {x}, R.Bd 0 x → leR R x R.kk
  BdS : ∀ {k x}, k < n → R.Bd (k + 1) x → x = R.z0 ∨ ∃ e, R.LE x e ∧ R.Bd k e ∧ ∀ d, R.Cm e d → R.Cm x d
  BdD : ∀ {k x y}, k ≤ n → R.Bd k x → R.lt y x → R.Bd k y
  sbV : ∀ {θ c d}, R.Sb θ c d → R.V d ∧ leR R θ d
  sbA : ∀ {θ c d e}, R.Sb θ c d → R.ar d e → (R.lt e θ → R.Cr θ c e) ∧ (leR R θ e → R.Sb θ c e)
  sbC : ∀ {θ c d}, R.V θ → R.Cm c d → (R.lt d θ → R.Cr θ c d) ∧ (leR R θ d → R.Sb θ c d)
  sbK : ∀ {θ c d e}, R.Sb θ c d → R.K d e → (R.lt e θ → R.Cr θ c e) ∧ (leR R θ e → R.Sb θ c e)
  sbI : ∀ {θ c d π}, R.Sb θ c d → R.ix d π → R.V π → R.Sb θ c π
  sbH : ∀ {θ c d e}, R.Hs θ c → R.Sb θ c d → R.st d e → R.lt e c
  sbR : ∀ {θ δ c}, R.V θ → R.V δ → (∀ d, R.Sb θ c d → leR R δ d) → (∀ e, R.Cr θ c e → R.lt e δ) → (∀ e, R.Cr δ c e → R.Cr θ c e) ∧ (R.Hs θ c → R.Hs δ c)
  ixV : ∀ {t π}, R.ix t π → R.V t ∧ R.lt t π ∧ (∃ a, R.st t a) ∧ (π = R.kk ∨ R.V π ∧ R.Sm π t)
  ixS : ∀ {d δ e a}, R.ix d δ → R.st d e → R.st δ a → R.lt a e
  ixB : ∀ {t s}, R.V t → R.V s → R.lt s t → R.Bt t s ∨ ∃ π, R.ix s π ∧ leR R π t
  BlI : ∀ {t η}, R.Bl t η → R.V t ∧ R.V η ∧ R.lt t η ∧ ∃ π, R.ix t π ∧ (π = η ∨ R.Bl π η)
  BlC : ∀ {δ γ π}, δ = γ ∨ R.Bl δ γ → R.ix γ π → R.V π → R.Bl δ π
  top : ∀ {δ}, R.V δ → ∃ τ, (δ = τ ∨ R.Bl δ τ) ∧ (R.Nx τ ∨ R.ix τ R.kk)
  coA : ∀ {δ a}, R.st δ a → R.Hs δ a ∧ ∀ e, R.Cr δ a e → R.K δ e
  coS : ∀ {δ γ b a}, δ = γ ∨ R.Bl δ γ → R.st γ b → R.st δ a → leR R b a ∧ R.Hs δ b ∧ ∀ e, R.Cr δ b e → R.K δ e
  coC : ∀ {δ γ ν c}, δ = γ ∨ R.Bl δ γ → R.dg γ ν → R.Cf ν c → R.Hs δ c ∧ ∀ e, R.Cr δ c e → R.K δ e
  ru : ∀ {γ π ν m a}, R.ix γ π → R.V π → R.dg γ ν → R.dg π m → R.st γ a → ∃ k, R.Ky m k ∧ R.Lw ν k ∧ ∀ i, R.Ky ν i → R.ll i k → R.Ky m i ∨ R.Up m a i
  ruK : ∀ {γ ν a}, R.ix γ R.kk → R.dg γ ν → R.st γ a → ∀ i, R.Ky ν i → R.Tp a i
  ruN : ∀ {τ m k ν}, R.Nx τ → R.dg τ m → R.Ky m k → R.Lw ν k → ∀ i, ¬ R.Ky ν i
  up : ∀ {m c k ν}, R.Up m c k → R.Lw ν k → (∃ k0, R.Ky m k0 ∧ R.Lw ν k0 ∧ ∀ i, R.ll i k0 → R.ll i k) ∨ ∃ k1, R.Ky m k1 ∧ R.Lw ν k1 ∧ ∀ i, R.Ky ν i → R.ll i k1 → R.ll i k ∨ ∃ c', R.lt c' c ∧ R.Cf ν c' ∧ R.Up m c' i
  tp : ∀ {c k ν}, R.Tp c k → R.Lw ν k → ∀ i, R.Ky ν i → R.ll i k ∨ ∃ c', R.lt c' c ∧ R.Cf ν c' ∧ R.Tp c' i
  lv1 : ∀ {i k}, R.ll i k → ∃ j, j < L ∧ R.Lv j k
  lv2 : ∀ {j i k}, j < L → R.Lv j k → R.ll i k → ∃ j', j' < j ∧ R.Lv j' i
  lv3 : ∀ {j j' k}, j < L → j' < L → R.Lv j k → R.Lv j' k → j = j'
  lvK : ∀ {ν k}, R.Ky ν k → ∃ j, j < L ∧ R.Lv j k
end ROCF.Ln

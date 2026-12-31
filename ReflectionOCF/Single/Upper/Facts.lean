import ReflectionOCF.Single.Upper.Relations

/-! # The facts about terms that are used in the well-ordering proof -/
namespace ROCF.Sw
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

section
variable {M : Type} (E : M → M → Prop) (T : M) (R : Rl M)
/-- Facts about terms. All expressions are below a tower of height `n`; there are `n + 1` levels. -/
structure Fc (n : ℕ) : Prop where
  ltT : ∀ {x y}, R.lt x y → E x T ∧ E y T ∧ R.Ob x ∧ R.Ob y
  tr : ∀ {x y z}, R.lt x y → R.lt y z → R.lt x z
  irr : ∀ {x}, ¬ R.lt x x
  tot : ∀ {x y}, R.Ob x → R.Ob y → R.lt x y ∨ x = y ∨ R.lt y x
  ObT : ∀ {x}, R.Ob x → E x T
  VO : ∀ {x}, R.V x → R.Ob x
  z0T : R.Ob R.z0
  z0l : ∀ {x}, ¬ R.lt x R.z0
  KV : ∀ {t d}, R.K t d → R.V t ∧ R.V d ∧ R.lt d t ∧ R.Sm d t
  crM : ∀ {θ c d0}, R.Cr θ c d0 → ∃ m, R.Cr θ c m ∧ ∀ d, R.Cr θ c d → leR R d m
  crV : ∀ {θ c d}, R.Cr θ c d → R.V d ∧ R.lt d θ
  Bt1 : ∀ {t s}, R.Bt t s → R.V t ∧ R.V s ∧ R.lt s t
  BtT : ∀ {t s u}, R.Bt t s → R.lt s u → leR R u t → R.V u → R.Bt u s
  climb : ∀ {t η}, R.V t → R.V η → R.lt t η → R.Bl t η ∨ (∃ δ, R.K η δ ∧ leR R t δ) ∨ ∃ τ, leR R t τ ∧ R.Bt η τ ∧ ∀ d, R.K τ d → R.K η d ∨ R.Ks t d
  ksI : ∀ {t d}, R.Ks t d → R.K t d ∨ ∃ e, R.K t e ∧ R.Ks e d
  tri : ∀ {v s a b}, R.Bt v s → R.st v a → R.st s b → R.lt b a ∨ (b = a ∧ ∃ ξ ν, R.dg s ξ ∧ R.dg v ν ∧ R.lt ξ ν) ∨ ∃ δ, R.K v δ ∧ leR R s δ
  -- the first argument
  stE : ∀ {v}, R.V v → ∃ a, R.st v a
  stB : ∀ {v a}, R.st v a → R.V v ∧ R.Tm a ∧ ∀ r, R.Rt a r → R.Sm r v
  st1 : ∀ {v a a'}, R.st v a → R.st v a' → a = a'
  coA : ∀ {v a}, R.st v a → R.Hs v a ∧ ∀ d, R.Cr v a d → R.K v d
  dgE : ∀ {v}, R.V v → ∃ α, R.dg v α
  dg1 : ∀ {v α α'}, R.dg v α → R.dg v α' → α = α'
  dgB : ∀ {v α}, R.dg v α → R.V v ∧ R.Ob α ∧ R.Bd n α
  coD : ∀ {v α c a}, R.dg v α → R.Co α c → R.st v a → leR R c a ∧ R.Hs v c ∧ ∀ d, R.Cr v c d → R.K v d
  dlE : ∀ {v α}, R.dg v α → ∃ ξ, R.dl v ξ ∧ R.lt ξ α ∧ ∀ c, R.Co ξ c → R.Co α c
  dl1 : ∀ {v ξ ξ'}, R.dl v ξ → R.dl v ξ' → ξ = ξ'
  BlI : ∀ {s v}, R.Bl s v → R.V s ∧ R.V v ∧ R.lt s v ∧ ∃ ξ' ξ, R.dl s ξ' ∧ R.dl v ξ ∧ R.lt ξ' ξ
  -- decomposition with a base point
  hsT : ∀ {θ c}, R.Hs θ c → R.Ob θ ∧ R.Tm c
  sbV : ∀ {θ c d}, R.Sb θ c d → R.V d
  sbK : ∀ {θ c d e}, R.Sb θ c d → R.K d e → R.Cr θ c e ∨ R.Sb θ c e
  sbH : ∀ {θ c d e}, R.Hs θ c → R.Sb θ c d → R.st d e → R.lt e c
  sbR : ∀ {θ c d e r}, R.Sb θ c d → R.st d e → R.Rt e r → R.Cr θ c r ∨ R.Sb θ c r
  rtN : ∀ {θ c r}, R.Hs θ c → R.Rt c r → R.Cr θ c r ∨ R.Sb θ c r
  -- values
  tmO : ∀ {a}, R.Tm a → R.Ob a
  tmV : ∀ {a}, R.V a → R.Tm a ∧ R.Rt a a
  tmD : ∀ {c a}, R.lt c a → R.Tm a → R.Tm c
  tmC : ∀ {a}, R.Tm a → a = R.z0 ∨ R.V a ∨ ∃ a', R.Tm a' ∧ R.Sm a' a ∧ R.lt a' a ∧ (∀ r, R.Rt a' r → R.Rt a r) ∧ ∀ c, R.lt c a → leR R c a'
  rtV : ∀ {a r}, R.Rt a r → R.V r
  -- expressions
  coT : ∀ {ξ c}, R.Co ξ c → R.Ob ξ ∧ R.Tm c
  SnT : ∀ {y e z}, R.Sn y e z → R.Ob y ∧ R.Ob e ∧ R.Ob z ∧ R.lt y z ∧ R.Sm y z ∧ ∀ d, R.Co y d ∨ R.Co e d → R.Co z d
  dec : ∀ {x}, R.Ob x → x ≠ R.z0 → ∃ y e, R.Sn y e x
  mid : ∀ {y e z x}, R.Sn y e z → R.lt y x → R.lt x z → ∃ x' e', R.Sn x' e' x ∧ R.lt e' e ∧ leR R y x'
  moE : ∀ {y e z}, R.Sn y e z → ∃ a b, R.Mo a b e
  moT : ∀ {a b e}, R.Mo a b e → R.Ob a ∧ R.Co e b ∧ ∀ c, R.Co a c → R.Co e c
  moL : ∀ {a b e a' b' e'}, R.Mo a b e → R.Mo a' b' e' → R.lt e' e → R.lt a' a ∨ (a' = a ∧ R.lt b' b)
  Bd0 : ∀ {x}, R.Bd 0 x → x = R.z0
  BdM : ∀ {k y e z a b}, k < n → R.Bd (k + 1) z → R.Sn y e z → R.Mo a b e → R.Bd k a
  BdD : ∀ {k x y}, k ≤ n → R.Bd k x → R.lt y x → R.Bd k y
  BdU : ∀ {k x}, k < n → R.Bd k x → R.Bd (k + 1) x
  lxE : ∀ {ξ}, R.Ob ξ → ∃ η, R.Lx ξ η
  lx1 : ∀ {ξ η η'}, R.Lx ξ η → R.Lx ξ η' → η = η'
  lxT : ∀ {ξ η}, R.Lx ξ η → R.Ob η ∧ (ξ ≠ R.z0 → R.Sm η ξ) ∧ ∀ c, R.Co η c → R.Co ξ c
  lxB : ∀ {k ξ η}, k < n → R.Bd (k + 1) ξ → R.Lx ξ η → R.Bd k η
  dfi : ∀ {ζ ξ}, R.lt ζ ξ → (∀ c, R.Co ζ c → ∃ c', R.Co ξ c' ∧ leR R c c') ∨ (∃ η η', R.Lx ζ η ∧ R.Lx ξ η' ∧ R.lt η η') ∨
    ∃ σ, R.lt ζ σ ∧ R.lt σ ξ ∧ ∀ c, R.Co σ c → (∃ c', R.Co ξ c' ∧ leR R c c') ∧ ∃ c', (c' = R.z0 ∨ R.Co ζ c') ∧ (∀ θ, R.Hs θ c' → R.Hs θ c) ∧ ∀ θ d, R.Cr θ c d → R.Cr θ c' d
  hsZ : ∃ θ, R.Hs θ R.z0
  crZ : ∀ {θ d}, ¬ R.Cr θ R.z0 d
  -- indices
  idT : ∀ {j k ξ b}, j ≤ n → R.Id j k ξ b → E k T ∧ R.Ob ξ ∧ R.Tm b ∧ R.Bd (n + 1 - j) ξ ∧ R.Lv j k
  idI : ∀ {j k ξ b ξ' b'}, j ≤ n → R.Id j k ξ b → R.Id j k ξ' b' → ξ = ξ' ∧ b = b'
  idU : ∀ {j k k' ξ b}, j ≤ n → R.Id j k ξ b → R.Id j k' ξ b → k = k'
  idE : ∀ {j ξ b}, j ≤ n → R.Ob ξ → R.Tm b → R.Bd (n + 1 - j) ξ → ∃ k, R.Id j k ξ b
  llL : ∀ {j j' i k}, j ≤ n → j' ≤ n → R.Lv j i → R.Lv j' k → (R.ll i k ↔ j < j')
  lv1 : ∀ {i k}, R.ll i k → ∃ j, j < n + 1 ∧ R.Lv j k
  lv2 : ∀ {j i k}, j < n + 1 → R.Lv j k → R.ll i k → ∃ j', j' < j ∧ R.Lv j' i
  lv3 : ∀ {j j' k}, j < n + 1 → j' < n + 1 → R.Lv j k → R.Lv j' k → j = j'
  lvK : ∀ {ν k}, R.Ky ν k → ∃ j, j < n + 1 ∧ R.Lv j k
  kyT : ∀ {ν k}, R.Ky ν k → E k T
  cfT : ∀ {ν c}, R.Cf ν c → E c T
  k0 : ∀ {i}, ¬ R.Ky R.z0 i
  c0 : ∀ {c}, ¬ R.Cf R.z0 c
  ciE : ∀ {j i ζ b}, j ≤ n → R.Ci j i ζ b → ζ ≠ R.z0 ∧ (R.Id j i ζ b ∨ (j < n ∧ ∃ η, R.Lx ζ η ∧ R.Ci (j + 1) i η b))
  ciI : ∀ {j i ζ b}, j ≤ n → R.Id j i ζ b → ζ ≠ R.z0 → R.Ci j i ζ b
  ciS : ∀ {j i ζ η b}, j < n → ζ ≠ R.z0 → R.Lx ζ η → R.Ci (j + 1) i η b → R.Ci j i ζ b
  ciT : ∀ {j i ζ b}, j ≤ n → R.Ci j i ζ b → ∃ j', j' < n + 1 ∧ j ≤ j' ∧ ∃ ξ', R.Id j' i ξ' b ∧ leR R ξ' ζ ∧ ∀ c, R.Co ξ' c → R.Co ζ c
  lwD : ∀ {j ν k ξ b}, j ≤ n → R.Id j k ξ b → R.Lw ν k → ∃ ζ, R.Tg ν ζ ∧ R.lt ζ ξ ∧ (∀ c, R.Co ζ c → leR R c b ∧ R.Cf ν c) ∧ ∀ i, R.Ky ν i → R.ll i k ∨ R.Ci j i ζ b
  tg1 : ∀ {ν ζ ζ'}, R.Tg ν ζ → R.Tg ν ζ' → ζ = ζ'
  lwM : ∀ {j ν k ξ b k' ξ' ζ}, j ≤ n → R.Id j k ξ b → R.Lw ν k → R.Id j k' ξ' b → R.Tg ν ζ → R.lt ζ ξ' → R.Lw ν k'
  rq : ∀ {j k ξ b ζ}, j ≤ n → R.Id j k ξ b → R.lt ζ ξ → (∀ c, R.Co ζ c → leR R c b) → ∀ {ν c0}, E ν T → R.Ob c0 →
    ∃ ν', E ν' T ∧ R.Lw ν' k ∧ (∀ i, R.Ky ν' i ↔ R.Ci j i ζ b ∨ (R.Ky ν i ∧ R.ll i k)) ∧ ∀ c, R.Cf ν' c ↔ R.Cf ν c ∨ R.Co ζ c ∨ c = c0
  ind : ∀ P : M → Prop, Dq E false (fun q : Unit × M => P q.2) → (∀ x, E x T → (∀ y, E y T → R.Sm y x → P y) → P x) → ∀ x, E x T → P x

variable {E T R}
theorem Fc.vT {n : ℕ} (F : Fc E T R n) {x : M} (h : R.V x) : E x T := F.ObT (F.VO h)
end
end ROCF.Sw

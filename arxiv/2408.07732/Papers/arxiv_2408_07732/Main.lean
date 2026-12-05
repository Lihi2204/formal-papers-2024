module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Müller, "A note about solvable and
   non-solvable finite groups of the same order type", arXiv:2408.07732 (v1),
   https://arxiv.org/abs/2408.07732v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_07732.FactorS3
public import Papers.arxiv_2408_07732.FactorsH
public import Papers.arxiv_2408_07732.FactorsS1S2
public import Papers.arxiv_2408_07732.S7PGL27

/-!
# Solvable and Non-Solvable Finite Groups of the Same Order Type (`arXiv:2408.07732v1`)

This module assembles Peter Müller's counterexample of order
$2^{13} \cdot 3^4 \cdot 7^3 = 227{,}598{,}336$ (`arXiv:2408.07732v1`) answering negatively John G.
Thompson's 1987 question (Kourovka Notebook, Problem 12.37) on whether two finite groups with the
same order type must share solvability. Forming the direct products
$$G = S_1 \times S_2 \times S_3, \qquad H = S_4 \times S_5 \times S_6 \times S_7,$$
we establish:

1. **Residue-modulo-exponent and positive-integer order-type characterizations**: for every monoid
   $M$ and $n \in \mathbb{N}$, $e_M(n) = e_M(n \bmod \mathrm{exp}(M))$; for finite groups $X$ and
   $Y$, equality of order types on $\mathbb{N}_{>0}$, equality of exponent types on
   $\mathbb{N}_{>0}$, and functional equality on $\mathbb{N}$ are all equivalent.
2. **Cardinalities and exact group exponents**: $|G| = |H| = 2^{13} \cdot 3^4 \cdot 7^3 =
   227{,}598{,}336$, $\mathrm{lcm}(\mathrm{exp}(S_1), \mathrm{exp}(S_2), \mathrm{exp}(S_3)) = 168$,
   $\mathrm{lcm}(\mathrm{exp}(S_4), \mathrm{exp}(S_5), \mathrm{exp}(S_6), \mathrm{exp}(S_7)) = 168$,
   and $\mathrm{exp}(G) = \mathrm{exp}(H) = 168$.
3. **Solvability of $G$ and non-solvability of $H$**: $G$ is solvable as a direct product of the
   solvable groups $S_1, S_2, S_3$, whereas $H$ contains an isomorphic copy of the perfect group
   $[S_7, S_7] \cong \mathrm{PSL}_2(\mathbb{F}_7)$ inside its derived subgroup $[H, H]$ and is not
   solvable.
4. **Divisor product identity, order-type equality, and main theorem**: for every divisor
   $n \mid 168$ (and hence for every $n \in \mathbb{N}$),
   $$e_{S_1}(n) \cdot e_{S_2}(n) \cdot e_{S_3}(n) =
     e_{S_4}(n) \cdot e_{S_5}(n) \cdot e_{S_6}(n) \cdot e_{S_7}(n),$$
   yielding $e_G = e_H$, $o_G = o_H$, `MullerOrderType.muller_main_theorem`, and the negative
   resolution `MullerOrderType.not_forall_isSolvable_of_orderType_eq` of Thompson's problem.

## Main declarations

- `MullerOrderType.exponentType_eq_mod_exponent`: $e_M(n) = e_M(n \bmod \mathrm{exp}(M))$.
- `MullerOrderType.orderType_pos_eq_iff_orderType_eq`,
  `MullerOrderType.orderType_pos_eq_iff_exponentType_pos_eq`: equivalence of $\mathbb{N}_{>0}$ and
  $\mathbb{N}$ formulations of $o_X = o_Y \iff e_X = e_Y$ for finite groups.
- `MullerOrderType.MullerG`, `MullerOrderType.MullerH`: the direct products
  $G = S_1 \times S_2 \times S_3$ and $H = S_4 \times S_5 \times S_6 \times S_7$.
- `MullerOrderType.mullerG_natCard`, `MullerOrderType.mullerG_natCard_factored`,
  `MullerOrderType.mullerH_natCard`, `MullerOrderType.mullerH_natCard_factored`:
  $|G| = |H| = 2^{13} \cdot 3^4 \cdot 7^3 = 227{,}598{,}336$.
- `MullerOrderType.lcm_exponents_G`, `MullerOrderType.lcm_exponents_H`,
  `MullerOrderType.mullerG_pow_168`, `MullerOrderType.mullerH_pow_168`,
  `MullerOrderType.mullerG_exponent`, `MullerOrderType.mullerH_exponent`: exact group exponents
  $\mathrm{exp}(G) = \mathrm{exp}(H) = 168$.
- `MullerOrderType.mullerG_isSolvable`, `MullerOrderType.s7DerivedToMullerHDerived`,
  `MullerOrderType.s7DerivedToMullerHDerived_injective`, `MullerOrderType.mullerH_not_isSolvable`:
  solvability of $G$ and non-solvability of $H$.
- `MullerOrderType.prod_exponentType_factors_eq_of_dvd`,
  `MullerOrderType.prod_exponentType_factors_eq`,
  `MullerOrderType.mullerG_exponentType_eq_mullerH`,
  `MullerOrderType.mullerG_orderType_eq_mullerH`,
  `MullerOrderType.mullerG_orderType_pos_eq_mullerH`: equality of exponent types and order types.
- `MullerOrderType.muller_main_theorem`, `MullerOrderType.muller_counterexample_summary`,
  `MullerOrderType.not_forall_isSolvable_of_orderType_eq`: main theorem and negative answer to
  Thompson's question.

## Source correspondence

- `order_type.tex`:
  - Abstract (lines 25–39) & Section 1 (lines 42–53): order type on $\mathbb{N}_{>0}$, Thompson's
    question, and common order $2^{13} \cdot 3^4 \cdot 7^3 = 227{,}598{,}336$
    (`MullerOrderType.orderType_pos_eq_iff_orderType_eq`, `MullerOrderType.mullerG_natCard`,
    `MullerOrderType.mullerG_natCard_factored`, `MullerOrderType.mullerH_natCard`,
    `MullerOrderType.mullerH_natCard_factored`,
    `MullerOrderType.not_forall_isSolvable_of_orderType_eq`).
  - Section 1, Theorem 1 (lines 83–87): `MullerOrderType.MullerG`, `MullerOrderType.MullerH`,
    `MullerOrderType.mullerG_orderType_eq_mullerH`,
    `MullerOrderType.mullerG_orderType_pos_eq_mullerH`, `MullerOrderType.mullerG_isSolvable`,
    `MullerOrderType.mullerH_not_isSolvable`, `MullerOrderType.muller_main_theorem`,
    `MullerOrderType.muller_counterexample_summary`.
  - Section 2 (lines 89–136): exponent type on $\mathbb{N}_{>0}$, residue modulo exponent,
    exact exponents $168$, perfect derived subgroup $S_7' = \mathrm{PSL}_2(7)$, and
    divisor-by-divisor product identity (`MullerOrderType.orderType_pos_eq_iff_exponentType_pos_eq`,
    `MullerOrderType.exponentType_eq_mod_exponent`, `MullerOrderType.lcm_exponents_G`,
    `MullerOrderType.lcm_exponents_H`, `MullerOrderType.mullerG_exponent`,
    `MullerOrderType.mullerH_exponent`, `MullerOrderType.s7DerivedToMullerHDerived`,
    `MullerOrderType.s7DerivedToMullerHDerived_injective`,
    `MullerOrderType.prod_exponentType_factors_eq_of_dvd`,
    `MullerOrderType.prod_exponentType_factors_eq`,
    `MullerOrderType.mullerG_exponentType_eq_mullerH`).

## Formalization Notes

None.
-/

public section

namespace MullerOrderType

/-! ### 1. Residue Modulo Exponent and Positive-Integer Order-Type Equivalence -/

/-- For every monoid $M$ and $n \in \mathbb{N}$, $e_M(n)$ depends only on the residue of $n$ modulo
the exponent $\mathrm{exp}(M)$: $e_M(n) = e_M(n \bmod \mathrm{exp}(M))$. -/
theorem exponentType_eq_mod_exponent (M : Type*) [Monoid M] (n : ℕ) :
    Monoid.exponentType M n = Monoid.exponentType M (n % Monoid.exponent M) := by
  have hset : Monoid.powSolSet n M = Monoid.powSolSet (n % Monoid.exponent M) M := by
    ext x
    simp only [Monoid.mem_powSolSet_iff]
    conv_lhs => rw [← Nat.div_add_mod n (Monoid.exponent M)]
    rw [pow_add, pow_mul, Monoid.pow_exponent_eq_one x, one_pow, one_mul]
  rw [Monoid.exponentType_def, Monoid.exponentType_def, hset]

/-- Two finite groups agree on `Monoid.orderType` at all positive integers if and only if their
`Monoid.orderType` functions agree on all of $\mathbb{N}$. -/
theorem orderType_pos_eq_iff_orderType_eq {X Y : Type*} [Group X] [Finite X] [Group Y] [Finite Y] :
    (∀ n > 0, Monoid.orderType X n = Monoid.orderType Y n) ↔
      Monoid.orderType X = Monoid.orderType Y := by
  refine ⟨fun h ↦ funext fun n ↦ ?_, fun h n _ ↦ congrFun h n⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Group.orderType_zero_of_finite, Group.orderType_zero_of_finite]
  · exact h n (Nat.pos_of_ne_zero hn)

private lemma exponentType_eq_natCard_of_forall_pow {X : Type*} [Group X] {N : ℕ}
    (hN : ∀ x : X, x ^ N = 1) : Monoid.exponentType X N = Nat.card X := by
  rw [Monoid.exponentType_def]
  have huniv : Monoid.powSolSet N X = Set.univ := by
    ext x
    simp [hN x]
  rw [huniv]
  exact Nat.card_congr (Equiv.Set.univ X)

/-- Two finite groups agree on `Monoid.orderType` at all positive integers if and only if they
agree on `Monoid.exponentType` at all positive integers. -/
theorem orderType_pos_eq_iff_exponentType_pos_eq {X Y : Type*} [Group X] [Finite X]
    [Group Y] [Finite Y] :
    (∀ n > 0, Monoid.orderType X n = Monoid.orderType Y n) ↔
      (∀ n > 0, Monoid.exponentType X n = Monoid.exponentType Y n) := by
  rw [orderType_pos_eq_iff_orderType_eq, Group.orderType_eq_iff_exponentType_eq]
  refine ⟨fun h n _ ↦ congrFun h n, fun h ↦ funext fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Monoid.exponentType_zero, Monoid.exponentType_zero]
    let N : ℕ := Nat.card X * Nat.card Y
    have hNpos : 0 < N := mul_pos Nat.card_pos Nat.card_pos
    have hXN : Monoid.exponentType X N = Nat.card X :=
      exponentType_eq_natCard_of_forall_pow fun x ↦ by
        simp only [N, pow_mul, pow_card_eq_one', one_pow]
    have hYN : Monoid.exponentType Y N = Nat.card Y :=
      exponentType_eq_natCard_of_forall_pow fun y ↦ by
        simp only [N, pow_mul', pow_card_eq_one', one_pow]
    rw [← hXN, ← hYN]
    exact h N hNpos
  · exact h n (Nat.pos_of_ne_zero hn)

/-! ### 2. The Counterexample Groups $G = S_1 \times S_2 \times S_3$ and
$H = S_4 \times S_5 \times S_6 \times S_7$ -/

/-- The finite solvable direct product $G = S_1 \times S_2 \times S_3$ of order
$2^{13} \cdot 3^4 \cdot 7^3 = 227{,}598{,}336$. -/
abbrev MullerG : Type := S1 × S2 × S3

/-- The finite non-solvable direct product $H = S_4 \times S_5 \times S_6 \times S_7$ of order
$2^{13} \cdot 3^4 \cdot 7^3 = 227{,}598{,}336$. -/
abbrev MullerH : Type := S4 × S5 × S6 × S7

/-- The group $G = S_1 \times S_2 \times S_3$ has cardinality $227{,}598{,}336$. -/
theorem mullerG_natCard : Nat.card MullerG = 227598336 := by
  rw [Nat.card_prod S1, Nat.card_prod S2, s1_natCard, s2_natCard, s3_natCard]

/-- Prime-factored cardinality of $G$: $|G| = 2^{13} \cdot 3^4 \cdot 7^3$. -/
theorem mullerG_natCard_factored : Nat.card MullerG = 2 ^ 13 * 3 ^ 4 * 7 ^ 3 :=
  mullerG_natCard

/-- The group $H = S_4 \times S_5 \times S_6 \times S_7$ has cardinality $227{,}598{,}336$. -/
theorem mullerH_natCard : Nat.card MullerH = 227598336 := by
  rw [Nat.card_prod S4, Nat.card_prod S5, Nat.card_prod S6, s4_natCard, s5_natCard, s6_natCard,
    s7_natCard]

/-- Prime-factored cardinality of $H$: $|H| = 2^{13} \cdot 3^4 \cdot 7^3$. -/
theorem mullerH_natCard_factored : Nat.card MullerH = 2 ^ 13 * 3 ^ 4 * 7 ^ 3 :=
  mullerH_natCard

/-! ### 3. Universal Power Bounds and Exact Group Exponents $168$ -/

/-- Least common multiple of the exponents of the factors $S_1, S_2, S_3$ of $G$:
$\mathrm{lcm}(42, \mathrm{lcm}(168, 84)) = 168$. -/
theorem lcm_exponents_G :
    (Monoid.exponent S1).lcm ((Monoid.exponent S2).lcm (Monoid.exponent S3)) = 168 := by
  rw [s1_exponent, s2_exponent, s3_exponent]
  decide

/-- Least common multiple of the exponents of the factors $S_4, S_5, S_6, S_7$ of $H$:
$\mathrm{lcm}(21, \mathrm{lcm}(12, \mathrm{lcm}(84, 168))) = 168$. -/
theorem lcm_exponents_H :
    (Monoid.exponent S4).lcm
      ((Monoid.exponent S5).lcm ((Monoid.exponent S6).lcm (Monoid.exponent S7))) = 168 := by
  rw [s4_exponent, s5_exponent, s6_exponent, s7_exponent]
  decide

/-- Every element $g \in G$ satisfies $g^{168} = 1$. -/
theorem mullerG_pow_168 (g : MullerG) : g ^ 168 = 1 :=
  Prod.ext (s1_pow_168 g.1) (Prod.ext (s2_pow_168 g.2.1) (s3_pow_168 g.2.2))

/-- Every element $h \in H$ satisfies $h^{168} = 1$. -/
theorem mullerH_pow_168 (h : MullerH) : h ^ 168 = 1 :=
  Prod.ext (s4_pow_168 h.1)
    (Prod.ext (s5_pow_168 h.2.1) (Prod.ext (s6_pow_168 h.2.2.1) (s7_pow_168 h.2.2.2)))

/-- The exact group exponent of $G = S_1 \times S_2 \times S_3$ is $168$. -/
theorem mullerG_exponent : Monoid.exponent MullerG = 168 := by
  apply Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one mullerG_pow_168)
  rw [← s2_exponent]
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ ?_
  have hpow := Monoid.pow_exponent_eq_one ((1, x, 1) : MullerG)
  exact congrArg (fun g : MullerG ↦ g.2.1) hpow

/-- The exact group exponent of $H = S_4 \times S_5 \times S_6 \times S_7$ is $168$. -/
theorem mullerH_exponent : Monoid.exponent MullerH = 168 := by
  apply Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one mullerH_pow_168)
  rw [← s7_exponent]
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ ?_
  have hpow := Monoid.pow_exponent_eq_one ((1, 1, 1, x) : MullerH)
  exact congrArg (fun h : MullerH ↦ h.2.2.2) hpow

/-! ### 4. Solvability of $G$ and Non-Solvability of $H$ -/

private lemma isSolvable_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Group.IsSolvable G₁] [Group.IsSolvable G₂] : Group.IsSolvable (G₁ × G₂) :=
  Group.isSolvable_of_ker_le_range (MonoidHom.inl G₁ G₂) (MonoidHom.snd G₁ G₂) fun x hx ↦
    ⟨x.1, Prod.ext rfl hx.symm⟩

/-- The direct product $G = S_1 \times S_2 \times S_3$ is solvable. -/
theorem mullerG_isSolvable : Group.IsSolvable MullerG := by
  have : Group.IsSolvable S1 := s1_isSolvable
  have : Group.IsSolvable S2 := s2_isSolvable
  have : Group.IsSolvable S3 := s3_isSolvable
  have : Group.IsSolvable (S2 × S3) := isSolvable_prod
  exact isSolvable_prod

private def inrS7ToMullerH : S7 →* MullerH :=
  (MonoidHom.inr S4 (S5 × S6 × S7)).comp
    ((MonoidHom.inr S5 (S6 × S7)).comp (MonoidHom.inr S6 S7))

private lemma inrS7ToMullerH_injective : Function.Injective inrS7ToMullerH := fun _ _ h ↦
  (Prod.mk.inj ((Prod.mk.inj ((Prod.mk.inj h).2)).2)).2

/-- Canonical injective homomorphism embedding the perfect derived subgroup
$[S_7, S_7] \cong \mathrm{PSL}_2(\mathbb{F}_7)$ into the derived subgroup $[H, H]$ of $H$. -/
def s7DerivedToMullerHDerived : ↥(_root_.commutator S7) →* ↥(_root_.commutator MullerH) where
  toFun x := ⟨inrS7ToMullerH x.1, by
    have hmap : Subgroup.map inrS7ToMullerH (_root_.commutator S7) ≤ _root_.commutator MullerH := by
      rw [_root_.commutator, _root_.commutator, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact hmap ⟨x.1, x.2, rfl⟩⟩
  map_one' := Subtype.ext (map_one inrS7ToMullerH)
  map_mul' x y := Subtype.ext (map_mul inrS7ToMullerH x.1 y.1)

/-- The embedding $[S_7, S_7] \hookrightarrow [H, H]$ is injective. -/
theorem s7DerivedToMullerHDerived_injective : Function.Injective s7DerivedToMullerHDerived :=
  fun _ _ h ↦ Subtype.ext (inrS7ToMullerH_injective (congrArg Subtype.val h))

/-- The direct product $H = S_4 \times S_5 \times S_6 \times S_7$ is not solvable, because the
derived subgroup $S_7' \cong \mathrm{PSL}_2(\mathbb{F}_7)$ is perfect. -/
theorem mullerH_not_isSolvable : ¬ Group.IsSolvable MullerH := by
  intro hSolv
  have hPerfect : Group.IsPerfect ↥(_root_.commutator S7) := s7_derived_isPerfect
  have hNontriv : Nontrivial ↥(_root_.commutator S7) := by
    by_contra hSub
    rw [not_nontrivial_iff_subsingleton] at hSub
    refine s7_not_isSolvable ⟨1, eq_bot_iff.mpr fun x hx ↦ ?_⟩
    rw [Subgroup.derivedSeries_one] at hx
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ 1))
  have hSubSolv : Group.IsSolvable ↥(_root_.commutator S7) :=
    Group.isSolvable_of_isSolvable_injective
      (f := (_root_.commutator MullerH).subtype.comp s7DerivedToMullerHDerived)
      (Subtype.val_injective.comp s7DerivedToMullerHDerived_injective)
  exact Group.IsPerfect.not_isSolvable ↥(_root_.commutator S7) hSubSolv

/-! ### 5. Divisor Product Identity, Exponent Type Equality, and Main Theorem -/

private lemma dvd_168_cases {d : ℕ} (hd : d ∣ 168) :
    d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 12 ∨
      d = 14 ∨ d = 21 ∨ d = 24 ∨ d = 28 ∨ d = 42 ∨ d = 56 ∨ d = 84 ∨ d = 168 := by
  have hmem : d ∈ Nat.divisors 168 := Nat.mem_divisors.mpr ⟨hd, by decide⟩
  have hdivs : Nat.divisors 168 =
      {1, 2, 3, 4, 6, 7, 8, 12, 14, 21, 24, 28, 42, 56, 84, 168} := by decide
  rw [hdivs] at hmem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

private lemma table_prod_eq_of_dvd {d : ℕ} (hd : d ∣ 168) :
    tableExpS1 d * tableExpS2 d * tableExpS3 d =
      tableExpS4 d * tableExpS5 d * tableExpS6 d * tableExpS7 d := by
  rcases dvd_168_cases hd with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Divisor product identity: for every divisor $n \mid 168$,
$$e_{S_1}(n) \cdot e_{S_2}(n) \cdot e_{S_3}(n) =
  e_{S_4}(n) \cdot e_{S_5}(n) \cdot e_{S_6}(n) \cdot e_{S_7}(n).$$ -/
theorem prod_exponentType_factors_eq_of_dvd {n : ℕ} (hn : n ∣ 168) :
    Monoid.exponentType S1 n * Monoid.exponentType S2 n * Monoid.exponentType S3 n =
      Monoid.exponentType S4 n * Monoid.exponentType S5 n *
        Monoid.exponentType S6 n * Monoid.exponentType S7 n := by
  rw [s1_exponentType hn, s2_exponentType hn, s3_exponentType hn, s4_exponentType_of_dvd hn,
    s5_exponentType_of_dvd hn, s6_exponentType_of_dvd hn, s7_exponentType n, Nat.gcd_eq_left hn]
  exact table_prod_eq_of_dvd hn

/-- Full product identity across all $n \in \mathbb{N}$:
$$e_{S_1}(n) \cdot e_{S_2}(n) \cdot e_{S_3}(n) =
  e_{S_4}(n) \cdot e_{S_5}(n) \cdot e_{S_6}(n) \cdot e_{S_7}(n).$$ -/
theorem prod_exponentType_factors_eq (n : ℕ) :
    Monoid.exponentType S1 n * Monoid.exponentType S2 n * Monoid.exponentType S3 n =
      Monoid.exponentType S4 n * Monoid.exponentType S5 n *
        Monoid.exponentType S6 n * Monoid.exponentType S7 n := by
  rw [s1_exponentType_eq n, s2_exponentType_eq n, s3_exponentType_eq n, s4_exponentType n,
    s5_exponentType n, s6_exponentType n, s7_exponentType n]
  exact table_prod_eq_of_dvd (Nat.gcd_dvd_right n 168)

/-- The finite groups $G = S_1 \times S_2 \times S_3$ and
$H = S_4 \times S_5 \times S_6 \times S_7$ have identical exponent type functions $e_G = e_H$. -/
theorem mullerG_exponentType_eq_mullerH :
    Monoid.exponentType MullerG = Monoid.exponentType MullerH := by
  ext n
  rw [Monoid.exponentType_prod S1, Monoid.exponentType_prod S2, Monoid.exponentType_prod S4,
    Monoid.exponentType_prod S5, Monoid.exponentType_prod S6, ← mul_assoc,
    prod_exponentType_factors_eq n]
  ring

/-- The finite groups $G = S_1 \times S_2 \times S_3$ and
$H = S_4 \times S_5 \times S_6 \times S_7$ have identical order type functions $o_G = o_H$. -/
theorem mullerG_orderType_eq_mullerH :
    Monoid.orderType MullerG = Monoid.orderType MullerH :=
  Group.orderType_eq_iff_exponentType_eq.mpr mullerG_exponentType_eq_mullerH

/-- For every positive integer $n > 0$, $G$ and $H$ have the same number of elements of order $n$:
$o_G(n) = o_H(n)$. -/
theorem mullerG_orderType_pos_eq_mullerH :
    ∀ n > 0, Monoid.orderType MullerG n = Monoid.orderType MullerH n :=
  orderType_pos_eq_iff_orderType_eq.mpr mullerG_orderType_eq_mullerH

/-- **Müller's Counterexample Theorem**: for $G = S_1 \times S_2 \times S_3$ and
$H = S_4 \times S_5 \times S_6 \times S_7$, $o_G = o_H$ and $G$ is solvable, whereas $H$ is not
solvable. -/
theorem muller_main_theorem :
    Monoid.orderType MullerG = Monoid.orderType MullerH ∧
      Group.IsSolvable MullerG ∧ ¬ Group.IsSolvable MullerH :=
  ⟨mullerG_orderType_eq_mullerH, mullerG_isSolvable, mullerH_not_isSolvable⟩

/-- Complete summary of Müller's counterexample of order
$2^{13} \cdot 3^4 \cdot 7^3 = 227{,}598{,}336$ and exponent $168$. -/
theorem muller_counterexample_summary :
    Monoid.orderType MullerG = Monoid.orderType MullerH ∧
      Monoid.exponentType MullerG = Monoid.exponentType MullerH ∧
      Group.IsSolvable MullerG ∧ ¬ Group.IsSolvable MullerH ∧
      Monoid.exponent MullerG = 168 ∧ Monoid.exponent MullerH = 168 ∧
      Nat.card MullerG = 2 ^ 13 * 3 ^ 4 * 7 ^ 3 ∧
      Nat.card MullerH = 2 ^ 13 * 3 ^ 4 * 7 ^ 3 ∧
      2 ^ 13 * 3 ^ 4 * 7 ^ 3 = 227598336 :=
  ⟨mullerG_orderType_eq_mullerH, mullerG_exponentType_eq_mullerH, mullerG_isSolvable,
    mullerH_not_isSolvable, mullerG_exponent, mullerH_exponent, mullerG_natCard_factored,
    mullerH_natCard_factored, rfl⟩

/-- Negative answer to John G. Thompson's 1987 question (Kourovka Notebook, Problem 12.37): it is
not true that for all finite groups $G$ and $H$ with the same order type, solvability of $G$
implies solvability of $H$. -/
theorem not_forall_isSolvable_of_orderType_eq :
    ¬ ∀ (G H : Type) [Group G] [Finite G] [Group H] [Finite H],
      (∀ n > 0, Monoid.orderType G n = Monoid.orderType H n) →
        Group.IsSolvable G → Group.IsSolvable H := fun h ↦
  mullerH_not_isSolvable (h MullerG MullerH mullerG_orderType_pos_eq_mullerH mullerG_isSolvable)

end MullerOrderType

end

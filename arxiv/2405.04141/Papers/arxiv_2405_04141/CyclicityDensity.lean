module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec, "Element orders in
   extraspecial groups", arXiv:2405.04141, https://arxiv.org/abs/2405.04141. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.SubsumDensity
public import PaperLib.GroupTheory.LatticeNormalReflection.CyclicityDegree
public import PaperLib.GroupTheory.SpecificGroups.ModularCyclicity

/-!
# Element Orders in Extraspecial Groups: Section 3 Cyclicity Degree Density

This module formalizes Section 1 (`Question 1.1`) and Section 3 (`Lemma 3.1`, `Theorem 3.2`,
`Corollary 3.3`) of Mihai-Silviu Lazorec, *Element orders in extraspecial groups*
(`arXiv:2405.04141`, `main.tex`).

Following `PaperLib.Analysis.Real.SubsumDensity`, `oddPrime k` (`Nat.oddPrime k`) enumerates the
odd primes starting at index `0` (`oddPrime 0 = 3`, `oddPrime 1 = 5`, ...), corresponding to the
paper's `1`-indexed $p_{k+1}$. For each odd prime $p$, `modPrimeCube p` (`ModularMaximalCyclicGroup
p 0`) is the extraspecial modular $p$-group $M_{p^3}$ of order $p^3$.

## Main declarations

* `cyclicityDeg`, `cyclicityDeg_def`, `FiniteGroupType`, `finiteGroupType_def`,
  `finiteGroupOf`, `finiteGroupOf_def`, `cyclicityDegree_finiteGroupOf`, `cyclicityDegreeSet`,
  `cyclicityDegreeSet_def`, `mem_cyclicityDegreeSet_iff`,
  `cyclicityDegree_mem_cyclicityDegreeSet`: finite-group packaging and cyclicity degree set
  $CD_{\mathcal{C}} \subseteq \mathbb{R}$.
* `oddPrime`, `oddPrime_def`, `modPrimeCube`, `modPrimeCube_def`, `Question1_1`,
  `question1_1_def`, `containsDistinctModProducts`, `containsDistinctModProducts_def`,
  `modPrimeCubeProd`, `modPrimeCubeProd_def`, `modPrimeCubeProd_mem`: Section 1 question and
  Section 3 class of finite direct products of distinct $M_{p^3}$ factors.
* `lemma_3_1_i`, `lemma_3_1_ii`, `lemma_3_1_iii`, `lemma_3_1_iv`, `lemma_3_1_v`,
  `lemma_3_1_v_modPrimeCube`, `lemma_3_1_vi_repaired`, `lemma_3_1_vi_counterexample_fin_two`,
  `lemma_3_1_vi_counterexample`: Section 3 preliminary lemmas, including the repaired coprime
  product multiplicativity formula and explicit $C_2 \times C_2$ counterexample (`4/5 ≠ 1`).
* `cyclicityDegree_modPrimeCubeProd`, `closure_subproduct_cyclicityDegree_eq_Icc`, `theorem_3_2`:
  density of $CD_{\mathcal{M}}$ in $[0, 1]$ whenever $\mathcal{M}$ contains all nonempty finite
  direct products of distinct odd-prime groups $M_{p^3}$.
* `corollary_3_3_i`, `corollary_3_3_ii`, `question_1_1_affirmative`: density for any superclass
  $\mathcal{C} \supseteq \mathcal{M}$ and affirmative answer to Question 1.1 via sequences of
  finite direct products of distinct $M_{p^3}$ groups.
* `univ_containsDistinctModProducts`, `closure_cyclicityDegreeSet_univ`,
  `cyclicityDeg_modPrimeCube_three`: non-vacuity and concrete witnesses.

## Source correspondence

* `main.tex`:
  * Section 1, `Question 1.1`: `Question1_1`, `question_1_1_affirmative`.
  * Section 3, `CD_{\mathcal{C}}` and `M_{p^3}`: `cyclicityDeg`, `FiniteGroupType`,
    `finiteGroupOf`, `cyclicityDegreeSet`, `oddPrime`, `modPrimeCube`,
    `containsDistinctModProducts`.
  * Section 3, `Lemma 3.1` (i)–(vi): `lemma_3_1_i`, `lemma_3_1_ii`, `lemma_3_1_iii`,
    `lemma_3_1_iv`, `lemma_3_1_v`, `lemma_3_1_v_modPrimeCube`, `lemma_3_1_vi_repaired`,
    `lemma_3_1_vi_counterexample_fin_two`, `lemma_3_1_vi_counterexample`.
  * Section 3, `Theorem 3.2`: `theorem_3_2`.
  * Section 3, `Corollary 3.3` (i)–(ii) and concluding structural remark: `corollary_3_3_i`,
    `corollary_3_3_ii`, `question_1_1_affirmative`.

## Formalization Notes

* Statement discrepancy in `main.tex`, Section 3, `Lemma 3.1` (vi): the displayed identity
  $\mathrm{cdeg}(\prod_{k \in I} G_k) = \prod_{k \in I} \mathrm{cdeg}(G_k)$ omits the hypothesis
  that the finite groups $(G_k)_{k \in I}$ have pairwise coprime orders. Without coprimality,
  `I := Fin 2` with $G_0 = G_1 = C_2$ gives $\mathrm{cdeg}(C_2 \times C_2) = 4/5 \neq 1 =
  \mathrm{cdeg}(C_2)^2$ (`lemma_3_1_vi_counterexample_fin_two`, `lemma_3_1_vi_counterexample`).
  `lemma_3_1_vi_repaired` supplies the exact pairwise-coprime hypothesis, which holds in
  `Theorem 3.2` because distinct odd-prime factors $M_{p_k^3}$ have pairwise coprime orders
  $p_k^3$.
-/

@[expose] public section

namespace Papers.arxiv_2405_04141

open Filter Set
open scoped Topology

/-! ### 1. Definitions and Finite-Group Packaging -/

section Definitions

/-- The cyclicity degree $\mathrm{cdeg}(G) = |\mathcal{C}(G)| / |\mathcal{L}(G)| \in \mathbb{Q}$
of a group `G` (equal to `0` on infinite groups). -/
noncomputable def cyclicityDeg (G : Type*) [Group G] : ℚ :=
  Group.cyclicityDegree G

/-- Definitional equation for `cyclicityDeg`. -/
theorem cyclicityDeg_def (G : Type*) [Group G] :
    cyclicityDeg G = Group.cyclicityDegree G := rfl

/-- Bundled type of finite groups in universe `Type`. -/
def FiniteGroupType : Type 1 :=
  Σ (G : Type), { _instG : Group G // Finite G }

/-- Definitional equation for `FiniteGroupType`. -/
theorem finiteGroupType_def :
    FiniteGroupType = Σ (G : Type), { _instG : Group G // Finite G } := rfl

/-- Packages a finite group `G` into `FiniteGroupType`. -/
def finiteGroupOf (G : Type) [Group G] [Finite G] : FiniteGroupType :=
  ⟨G, ⟨inferInstance, inferInstance⟩⟩

/-- Definitional equation for `finiteGroupOf`. -/
theorem finiteGroupOf_def (G : Type) [Group G] [Finite G] :
    finiteGroupOf G = ⟨G, ⟨inferInstance, inferInstance⟩⟩ := rfl

/-- Cyclicity degree of a packaged group `finiteGroupOf G` agrees with `Group.cyclicityDegree G`. -/
@[simp]
theorem cyclicityDegree_finiteGroupOf (G : Type) [Group G] [Finite G] :
    @Group.cyclicityDegree (finiteGroupOf G).1 (finiteGroupOf G).2.1 =
      Group.cyclicityDegree G := rfl

/-- The set $CD_{\mathcal{C}} = \{ \mathrm{cdeg}(G) \mid G \in \mathcal{C} \} \subseteq
\mathbb{R}$ of real cyclicity degrees attained by groups in a class `C`. -/
noncomputable def cyclicityDegreeSet (C : Set FiniteGroupType) : Set ℝ :=
  { r : ℝ | ∃ g ∈ C, r = (@Group.cyclicityDegree g.1 g.2.1 : ℝ) }

/-- Definitional equation for `cyclicityDegreeSet`. -/
theorem cyclicityDegreeSet_def (C : Set FiniteGroupType) :
    cyclicityDegreeSet C =
      { r : ℝ | ∃ g ∈ C, r = (@Group.cyclicityDegree g.1 g.2.1 : ℝ) } := rfl

/-- Membership characterization for `cyclicityDegreeSet`. -/
@[simp]
theorem mem_cyclicityDegreeSet_iff {C : Set FiniteGroupType} {r : ℝ} :
    r ∈ cyclicityDegreeSet C ↔ ∃ g ∈ C, r = (@Group.cyclicityDegree g.1 g.2.1 : ℝ) :=
  Iff.rfl

/-- If `finiteGroupOf G ∈ C`, then `(Group.cyclicityDegree G : ℝ) ∈ cyclicityDegreeSet C`. -/
theorem cyclicityDegree_mem_cyclicityDegreeSet {C : Set FiniteGroupType}
    {G : Type} [Group G] [Finite G] (hG : finiteGroupOf G ∈ C) :
    (Group.cyclicityDegree G : ℝ) ∈ cyclicityDegreeSet C :=
  ⟨finiteGroupOf G, hG, rfl⟩

/-- The `k`-th odd prime, zero-indexed (`oddPrime 0 = 3`, `oddPrime 1 = 5`, ...), matching
`Nat.oddPrime k` (and corresponding to the `1`-indexed $p_{k+1}$). -/
noncomputable def oddPrime (k : ℕ) : ℕ :=
  Nat.oddPrime k

/-- Definitional equation for `oddPrime`. -/
theorem oddPrime_def (k : ℕ) : oddPrime k = Nat.oddPrime k := rfl

/-- The extraspecial modular $p$-group $M_{p^3} = \mathrm{Mod}_{p, 0}$ of order $p^3$. -/
abbrev modPrimeCube (p : ℕ) : Type :=
  ModularMaximalCyclicGroup p 0

/-- Definitional equation for `modPrimeCube`. -/
theorem modPrimeCube_def (p : ℕ) : modPrimeCube p = ModularMaximalCyclicGroup p 0 := rfl

/-- Tărnăuceanu–Tóth density question: for every $a \in [0, 1]$, does there exist a sequence of
finite groups $(G_n)_{n \ge 0}$ with $\lim_{n \to \infty} \mathrm{cdeg}(G_n) = a$? -/
def Question1_1 : Prop :=
  ∀ a ∈ Set.Icc (0 : ℝ) 1, ∃ (G : ℕ → FiniteGroupType),
    Tendsto (fun n ↦ (@Group.cyclicityDegree (G n).1 (G n).2.1 : ℝ)) atTop (𝓝 a)

/-- Definitional equation for `Question1_1`. -/
theorem question1_1_def :
    Question1_1 =
      (∀ a ∈ Set.Icc (0 : ℝ) 1, ∃ (G : ℕ → FiniteGroupType),
        Tendsto (fun n ↦ (@Group.cyclicityDegree (G n).1 (G n).2.1 : ℝ)) atTop (𝓝 a)) := rfl

/-- Predicate expressing that a class `M : Set FiniteGroupType` contains all nonempty finite
direct products of distinct odd-prime extraspecial modular groups $M_{p^3}$. -/
def containsDistinctModProducts (M : Set FiniteGroupType) : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (p : Fin m → ℕ) (hp : ∀ i, (p i).Prime ∧ p i ≠ 2),
    Function.Injective p →
    @finiteGroupOf (∀ i : Fin m, ModularMaximalCyclicGroup (p i) 0) inferInstance
      (@Pi.finite _ _ _ fun i ↦ ModularMaximalCyclicGroup.finite (hp i).1 0) ∈ M

/-- Definitional equation for `containsDistinctModProducts`. -/
theorem containsDistinctModProducts_def (M : Set FiniteGroupType) :
    containsDistinctModProducts M =
      (∀ (m : ℕ), 1 ≤ m → ∀ (p : Fin m → ℕ) (hp : ∀ i, (p i).Prime ∧ p i ≠ 2),
        Function.Injective p →
        @finiteGroupOf (∀ i : Fin m, ModularMaximalCyclicGroup (p i) 0) inferInstance
          (@Pi.finite _ _ _ fun i ↦ ModularMaximalCyclicGroup.finite (hp i).1 0) ∈ M) := rfl

/-- Packaged finite direct product $\prod_{i < |I|} M_{p_{k_i}^3}$ indexed in increasing order
over a finite set `I : Finset ℕ` of odd-prime indices. -/
noncomputable def modPrimeCubeProd (I : Finset ℕ) : FiniteGroupType :=
  @finiteGroupOf
    (∀ i : Fin I.card, ModularMaximalCyclicGroup (Nat.oddPrime (I.orderEmbOfFin rfl i)) 0)
    inferInstance
    (@Pi.finite _ _ _ fun i ↦
      ModularMaximalCyclicGroup.finite (Nat.oddPrime_prime (I.orderEmbOfFin rfl i)) 0)

/-- Definitional equation for `modPrimeCubeProd`. -/
theorem modPrimeCubeProd_def (I : Finset ℕ) :
    modPrimeCubeProd I =
      @finiteGroupOf
        (∀ i : Fin I.card, ModularMaximalCyclicGroup (Nat.oddPrime (I.orderEmbOfFin rfl i)) 0)
        inferInstance
        (@Pi.finite _ _ _ fun i ↦
          ModularMaximalCyclicGroup.finite (Nat.oddPrime_prime (I.orderEmbOfFin rfl i)) 0) :=
  rfl

/-- For every nonempty `I : Finset ℕ`, `modPrimeCubeProd I` belongs to any class `M` satisfying
`containsDistinctModProducts M`. -/
theorem modPrimeCubeProd_mem {M : Set FiniteGroupType} (hM : containsDistinctModProducts M)
    {I : Finset ℕ} (hI : I.Nonempty) : modPrimeCubeProd I ∈ M := by
  let p : Fin I.card → ℕ := fun i ↦ Nat.oddPrime (I.orderEmbOfFin rfl i)
  have hp : ∀ i, (p i).Prime ∧ p i ≠ 2 := fun i ↦
    ⟨Nat.oddPrime_prime _, Nat.oddPrime_ne_two _⟩
  have hinj : Function.Injective p := fun i j hij ↦
    (I.orderEmbOfFin rfl).injective (Nat.oddPrime_injective hij)
  exact hM I.card hI.card_pos p hp hinj

end Definitions

/-! ### 2. Preliminary Results (Real Series, Topology, Modular Groups, and Products) -/

section Preliminaries

/-- Limit comparison test for positive sequences: if `0 < x k`, `0 < y k`, and `x k / y k → L`
with `0 < L`, then `Summable x ↔ Summable y`. -/
theorem lemma_3_1_i {x y : ℕ → ℝ} (hx : ∀ k, 0 < x k) (hy : ∀ k, 0 < y k)
    {L : ℝ} (hL : 0 < L) (h : Tendsto (fun k ↦ x k / y k) atTop (𝓝 L)) :
    Summable x ↔ Summable y :=
  Real.summable_iff_of_tendsto_div_pos hx hy hL h

/-- Divergence of the series of reciprocals of the odd primes:
`¬ Summable (fun k ↦ 1 / (oddPrime k : ℝ))`. -/
theorem lemma_3_1_ii : ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / (oddPrime k : ℝ)) :=
  Nat.not_summable_one_div_oddPrime

/-- Subsum density in `[0, ∞)`: if `0 ≤ x k`, `x k → 0`, and `¬ Summable x`, then the nonempty
finite subsums of `x` are dense in `Set.Ici (0 : ℝ)`. -/
theorem lemma_3_1_iii {x : ℕ → ℝ} (hx_nonneg : ∀ k, 0 ≤ x k)
    (hx_zero : Tendsto x atTop (𝓝 0)) (hx_div : ¬ Summable x) :
    closure { r : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ r = ∑ k ∈ I, x k } = Set.Ici (0 : ℝ) :=
  Real.closure_finset_sum_eq_Ici_of_tendsto_zero_of_not_summable hx_nonneg hx_zero hx_div

/-- Continuous maps preserve equality of closures of subsets: if `f` is continuous and
`closure A = closure B`, then `closure (f '' A) = closure (f '' B)`. -/
theorem lemma_3_1_iv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {A B : Set X} (hAB : closure A = closure B) :
    closure (f '' A) = closure (f '' B) :=
  hf.closure_image_eq_of_closure_eq hAB

/-- Cyclicity degree of the modular $p$-group $M_{p^n} = \mathrm{Mod}_{p, n - 3}$ for prime $p$
and $n \ge 3$ (with $n \ge 4$ when $p = 2$). -/
theorem lemma_3_1_v {p n : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (h : p ≠ 2 ∨ 4 ≤ n) :
    Group.cyclicityDegree (ModularMaximalCyclicGroup p (n - 3)) =
      (((n - 1 : ℕ) : ℚ) * p + 2) / (((n - 1 : ℕ) : ℚ) * p + n + 1) :=
  ModularMaximalCyclicGroup.cyclicityDegree_sub_three hn h

/-- Specialization of the modular cyclicity degree formula to `modPrimeCube p` ($M_{p^3}$) for
an odd prime $p$: $\mathrm{cdeg}(M_{p^3}) = (p + 1) / (p + 2)$. -/
theorem lemma_3_1_v_modPrimeCube {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Group.cyclicityDegree (modPrimeCube p) = ((p : ℚ) + 1) / ((p : ℚ) + 2) :=
  ModularMaximalCyclicGroup.cyclicityDegree_zero_of_odd
    ((Fact.out : p.Prime).odd_of_ne_two hp2)

/-- Repaired direct-product multiplicativity of `Group.cyclicityDegree`: for any finite family
`(G i)_{i ∈ I}` of finite groups with pairwise coprime orders, the cyclicity degree of `∀ i, G i`
equals the product `∏ i, Group.cyclicityDegree (G i)`. -/
theorem lemma_3_1_vi_repaired {I : Type*} [Fintype I] {G : I → Type*}
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) :
    Group.cyclicityDegree (∀ i, G i) = ∏ i, Group.cyclicityDegree (G i) :=
  Group.cyclicityDegree_pi_of_pairwise_coprime hcop

private def piFinTwoMulEquiv (H : Type*) [Group H] : (Fin 2 → H) ≃* H × H where
  toFun f := (f 0, f 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := Prod.ext rfl rfl
  map_mul' _ _ := rfl

/-- Explicit non-coprime counterexample on `I = Fin 2` with `G _ = Multiplicative (ZMod 2)`:
$\mathrm{cdeg}(C_2 \times C_2) = 4/5 \neq 1 = \mathrm{cdeg}(C_2)^2$. -/
theorem lemma_3_1_vi_counterexample_fin_two :
    Group.cyclicityDegree (Fin 2 → Multiplicative (ZMod 2)) = 4 / 5 ∧
    (∏ _ : Fin 2, Group.cyclicityDegree (Multiplicative (ZMod 2))) = 1 ∧
    Group.cyclicityDegree (Fin 2 → Multiplicative (ZMod 2)) ≠
      ∏ _ : Fin 2, Group.cyclicityDegree (Multiplicative (ZMod 2)) := by
  have hlhs : Group.cyclicityDegree (Fin 2 → Multiplicative (ZMod 2)) = 4 / 5 :=
    (Group.cyclicityDegree_congr (piFinTwoMulEquiv (Multiplicative (ZMod 2)))).trans
      Group.cyclicityDegree_zmod_two_prod
  have hrhs : (∏ _ : Fin 2, Group.cyclicityDegree (Multiplicative (ZMod 2))) = 1 := by
    rw [Fin.prod_univ_two, Group.cyclicityDegree_multiplicative_zmod 2, one_mul]
  have hne : Group.cyclicityDegree (Fin 2 → Multiplicative (ZMod 2)) ≠
      ∏ _ : Fin 2, Group.cyclicityDegree (Multiplicative (ZMod 2)) := by
    rw [Group.cyclicityDegree_congr (piFinTwoMulEquiv (Multiplicative (ZMod 2))),
      Fin.prod_univ_two]
    exact Group.cyclicityDegree_zmod_two_prod_ne_mul
  exact ⟨hlhs, hrhs, hne⟩

/-- Existential counterexample showing that direct-product multiplicativity of
`Group.cyclicityDegree` can fail when the pairwise coprimality hypothesis is omitted. -/
theorem lemma_3_1_vi_counterexample :
    ∃ (I : Type) (_ : Nonempty I) (_ : Fintype I) (G : I → Type)
      (_ : ∀ i, Group (G i)) (_ : ∀ i, Finite (G i)),
      Group.cyclicityDegree (∀ i, G i) ≠ ∏ i, Group.cyclicityDegree (G i) :=
  ⟨Fin 2, inferInstance, inferInstance, fun _ ↦ Multiplicative (ZMod 2), inferInstance,
    inferInstance, lemma_3_1_vi_counterexample_fin_two.2.2⟩

end Preliminaries

/-! ### 3. Main Density Theorem and Corollary -/

section DensityMain

/-- Exact real cyclicity degree of `modPrimeCubeProd I`:
$\mathrm{cdeg}\big(\prod_{k \in I} M_{p_k^3}\big) = \prod_{k \in I} \frac{p_k + 1}{p_k + 2}$. -/
theorem cyclicityDegree_modPrimeCubeProd (I : Finset ℕ) :
    (@Group.cyclicityDegree (modPrimeCubeProd I).1 (modPrimeCubeProd I).2.1 : ℝ) =
      ∏ k ∈ I, ((oddPrime k : ℝ) + 1) / ((oddPrime k : ℝ) + 2) := by
  let p : Fin I.card → ℕ := fun i ↦ Nat.oddPrime (I.orderEmbOfFin rfl i)
  have : ∀ i, Finite (ModularMaximalCyclicGroup (p i) 0) :=
    fun i ↦ ModularMaximalCyclicGroup.finite (Nat.oddPrime_prime (I.orderEmbOfFin rfl i)) 0
  have hcop : Pairwise fun i j : Fin I.card ↦
      Nat.Coprime (Nat.card (ModularMaximalCyclicGroup (p i) 0))
        (Nat.card (ModularMaximalCyclicGroup (p j) 0)) := by
    intro i j hij
    rw [ModularMaximalCyclicGroup.nat_card, ModularMaximalCyclicGroup.nat_card]
    have hne : p i ≠ p j := fun h ↦
      hij ((I.orderEmbOfFin rfl).injective (Nat.oddPrime_injective h))
    exact ((Nat.coprime_primes (Nat.oddPrime_prime _) (Nat.oddPrime_prime _)).mpr hne).pow 3 3
  have hdeg_q : @Group.cyclicityDegree (modPrimeCubeProd I).1 (modPrimeCubeProd I).2.1 =
      ∏ i : Fin I.card, (((p i : ℚ) + 1) / ((p i : ℚ) + 2)) := by
    change Group.cyclicityDegree (∀ i : Fin I.card, ModularMaximalCyclicGroup (p i) 0) = _
    rw [lemma_3_1_vi_repaired hcop]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have : Fact (p i).Prime := ⟨Nat.oddPrime_prime _⟩
    exact lemma_3_1_v_modPrimeCube (Nat.oddPrime_ne_two _)
  have hdeg_r : (@Group.cyclicityDegree (modPrimeCubeProd I).1 (modPrimeCubeProd I).2.1 : ℝ) =
      ∏ i : Fin I.card, (((oddPrime (I.orderEmbOfFin rfl i) : ℝ) + 1) /
        ((oddPrime (I.orderEmbOfFin rfl i) : ℝ) + 2)) := by
    rw [hdeg_q]
    push_cast [oddPrime_def, p]
    rfl
  rw [hdeg_r]
  refine Finset.prod_bij (fun (i : Fin I.card) (_ : i ∈ Finset.univ) ↦ I.orderEmbOfFin rfl i)
    (fun i _ ↦ Finset.orderEmbOfFin_mem I rfl i)
    (fun i₁ _ i₂ _ h ↦ (I.orderEmbOfFin rfl).injective h)
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨i, hi⟩ := (I.orderIsoOfFin rfl).surjective ⟨k, hk⟩
  exact ⟨i, Finset.mem_univ i, congrArg Subtype.val hi⟩

/-- The real cyclicity degrees of nonempty finite direct products `modPrimeCubeProd I` are dense
in `Set.Icc (0 : ℝ) 1`. -/
theorem closure_subproduct_cyclicityDegree_eq_Icc :
    closure { r : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧
      r = (@Group.cyclicityDegree (modPrimeCubeProd I).1 (modPrimeCubeProd I).2.1 : ℝ) } =
      Set.Icc (0 : ℝ) 1 := by
  let a : ℕ → ℝ := fun k ↦ ((oddPrime k : ℝ) + 1) / ((oddPrime k : ℝ) + 2)
  have ha_mem : ∀ k, 0 < a k ∧ a k < 1 := fun k ↦ by
    have hp : (0 : ℝ) < (oddPrime k : ℝ) := by
      exact_mod_cast (Nat.oddPrime_prime k).pos
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have ha_sub : ∀ k, 1 - a k = (1 : ℝ) / ((oddPrime k : ℝ) + 2) := fun k ↦ by
    have hden0 : (oddPrime k : ℝ) + 2 ≠ 0 := by
      have hp : (0 : ℝ) < (oddPrime k : ℝ) := by exact_mod_cast (Nat.oddPrime_prime k).pos
      linarith
    dsimp only [a]
    field_simp [hden0]
    ring
  have ha_one : Tendsto a atTop (𝓝 1) := by
    have hoddR : Tendsto (fun k : ℕ ↦ (oddPrime k : ℝ)) atTop atTop := by
      simp_rw [oddPrime_def]
      exact tendsto_natCast_atTop_atTop.comp Nat.tendsto_oddPrime_atTop
    have hinv0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((oddPrime k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hoddR.atTop_add tendsto_const_nhds)
    have hlim : Tendsto (fun k ↦ 1 - (1 : ℝ) / ((oddPrime k : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv0
    refine hlim.congr' ?_
    filter_upwards with k
    linarith [ha_sub k]
  have ha_div : ¬ Summable (fun k ↦ 1 - a k) := by
    have heq : (fun k ↦ 1 - a k) = fun k ↦ (1 : ℝ) / ((Nat.oddPrime k : ℝ) + 2) := by
      ext k
      rw [ha_sub k, oddPrime_def]
    rw [heq]
    exact Nat.not_summable_one_div_oddPrime_add_const (by norm_num)
  have hcl := Real.closure_finset_prod_eq_Icc_of_tendsto_one_of_not_summable_one_sub
    ha_mem ha_one ha_div
  have hset : { r : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧
      r = (@Group.cyclicityDegree (modPrimeCubeProd I).1 (modPrimeCubeProd I).2.1 : ℝ) } =
      { r : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ r = ∏ k ∈ I, a k } := by
    ext r
    simp only [Set.mem_ofPred_eq, cyclicityDegree_modPrimeCubeProd, a]
  rw [hset]
  exact hcl

/-- If `M : Set FiniteGroupType` contains all nonempty finite direct products of distinct odd-prime
groups $M_{p^3}$, then `cyclicityDegreeSet M` has closure `Set.Icc (0 : ℝ) 1`. -/
theorem theorem_3_2 {M : Set FiniteGroupType} (hM : containsDistinctModProducts M) :
    closure (cyclicityDegreeSet M) = Set.Icc (0 : ℝ) 1 := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal (fun r hr ↦ ?_) isClosed_Icc
    rcases hr with ⟨g, _, rfl⟩
    exact ⟨by exact_mod_cast (@Group.cyclicityDegree_nonneg g.1 g.2.1),
      by exact_mod_cast (@Group.cyclicityDegree_le_one g.1 g.2.1)⟩
  · rw [← closure_subproduct_cyclicityDegree_eq_Icc]
    refine closure_mono fun r hr ↦ ?_
    rcases hr with ⟨I, hI, rfl⟩
    exact ⟨modPrimeCubeProd I, modPrimeCubeProd_mem hM hI, rfl⟩

/-- Every superclass `C ⊇ M` of a class `M` satisfying `containsDistinctModProducts M` also has
`closure (cyclicityDegreeSet C) = Set.Icc (0 : ℝ) 1`. -/
theorem corollary_3_3_i {M C : Set FiniteGroupType}
    (hM : containsDistinctModProducts M) (hMC : M ⊆ C) :
    closure (cyclicityDegreeSet C) = Set.Icc (0 : ℝ) 1 := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal (fun r hr ↦ ?_) isClosed_Icc
    rcases hr with ⟨g, _, rfl⟩
    exact ⟨by exact_mod_cast (@Group.cyclicityDegree_nonneg g.1 g.2.1),
      by exact_mod_cast (@Group.cyclicityDegree_le_one g.1 g.2.1)⟩
  · rw [← theorem_3_2 hM]
    exact closure_mono fun r ⟨g, hgM, hr⟩ ↦ ⟨g, hMC hgM, hr⟩

/-- For every `a ∈ Set.Icc (0 : ℝ) 1`, there exists a sequence `G : ℕ → FiniteGroupType` whose
cyclicity degrees converge to `a`, with every term `G n` equal to a finite direct product of
distinct odd-prime extraspecial groups $M_{p^3}$. -/
theorem corollary_3_3_ii {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (G : ℕ → FiniteGroupType),
      (∀ n, ∃ I : Finset ℕ, I.Nonempty ∧ G n = modPrimeCubeProd I) ∧
      Tendsto (fun n ↦ (@Group.cyclicityDegree (G n).1 (G n).2.1 : ℝ)) atTop (𝓝 a) := by
  have ha_cl : a ∈ closure { r : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧
      r = (@Group.cyclicityDegree (modPrimeCubeProd I).1 (modPrimeCubeProd I).2.1 : ℝ) } := by
    rw [closure_subproduct_cyclicityDegree_eq_Icc]
    exact ha
  have hex : ∀ n : ℕ, ∃ I : Finset ℕ, I.Nonempty ∧
      dist (@Group.cyclicityDegree (modPrimeCubeProd I).1 (modPrimeCubeProd I).2.1 : ℝ) a <
        1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨r, ⟨I, hI, rfl⟩, hr_dist⟩ :=
      Metric.mem_closure_iff.mp ha_cl (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨I, hI, dist_comm a _ ▸ hr_dist⟩
  let I_seq : ℕ → Finset ℕ := fun n ↦ Classical.choose (hex n)
  have hI_spec : ∀ n : ℕ, (I_seq n).Nonempty ∧
      dist (@Group.cyclicityDegree (modPrimeCubeProd (I_seq n)).1
        (modPrimeCubeProd (I_seq n)).2.1 : ℝ) a < 1 / ((n : ℝ) + 1) :=
    fun n ↦ Classical.choose_spec (hex n)
  let G : ℕ → FiniteGroupType := fun n ↦ modPrimeCubeProd (I_seq n)
  refine ⟨G, fun n ↦ ⟨I_seq n, (hI_spec n).1, rfl⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ (hI_spec n).2.trans_le ?_⟩
  have hN_le : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
  exact (one_div_le_one_div_of_le (by positivity) hN_le).trans hN.le

/-- Affirmative answer to Question 1.1: for every `a ∈ Set.Icc (0 : ℝ) 1`, there exists a sequence
of finite groups whose cyclicity degrees converge to `a`. -/
theorem question_1_1_affirmative : Question1_1 := by
  intro a ha
  obtain ⟨G, _, hG⟩ := corollary_3_3_ii ha
  exact ⟨G, hG⟩

end DensityMain

/-! ### 4. Concrete Witnesses and Non-Vacuity -/

section Witnesses

/-- Non-vacuity witness: the class `Set.univ` of all finite groups satisfies
`containsDistinctModProducts`. -/
theorem univ_containsDistinctModProducts :
    containsDistinctModProducts (Set.univ : Set FiniteGroupType) :=
  fun _ _ _ _ _ ↦ Set.mem_univ _

/-- The set of cyclicity degrees of all finite groups is dense in `Set.Icc (0 : ℝ) 1`. -/
theorem closure_cyclicityDegreeSet_univ :
    closure (cyclicityDegreeSet (Set.univ : Set FiniteGroupType)) = Set.Icc (0 : ℝ) 1 :=
  theorem_3_2 univ_containsDistinctModProducts

/-- Concrete evaluation at the smallest odd prime `p = 3`:
`cyclicityDeg (modPrimeCube 3) = 4 / 5`. -/
theorem cyclicityDeg_modPrimeCube_three : cyclicityDeg (modPrimeCube 3) = 4 / 5 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [cyclicityDeg_def]
  exact (lemma_3_1_v_modPrimeCube (p := 3) (by decide)).trans (by norm_num)

end Witnesses

end Papers.arxiv_2405_04141

end

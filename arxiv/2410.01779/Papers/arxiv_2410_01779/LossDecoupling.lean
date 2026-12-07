module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuandong Tian, "Composing Global Solutions
   to Reasoning Tasks via Algebraic Objects in Neural Nets", arXiv:2410.01779 (v4),
   https://arxiv.org/abs/2410.01779v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Papers.arxiv_2410_01779.WeightSemiring
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Character Functions of Finite Abelian Groups and Analytic $L_2$ Loss Decoupling

This module formalizes the character-theoretic Fourier representation of a two-layer neural network
with quadratic activation $\sigma(x) = x^2$ trained with zero-mean projected $L_2$ loss on group
multiplication in a finite Abelian group $G$ (`arXiv:2410.01779v4`), together with the proof that
the spatial $L_2$ loss decouples across nonzero frequencies into the analytic spectral loss
expressed in terms of cubic sum potentials $r_{k_1 k_2 k}$ and $r_{p k_1 k_2 k}$, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2410_01779.DualGroup`: The character group
  $\hat{G} = \mathrm{AddChar}\ G\ \mathbb{C}$ of a finite Abelian group $G$.
* `Papers.arxiv_2410_01779.char_norm_eq_one`, `Papers.arxiv_2410_01779.char_orthonormality`,
  `Papers.arxiv_2410_01779.finiteAbelian_character_properties`: Unit-circle representation,
  cardinality $|\hat{G}| = |G|$, conjugate inversion, orthonormality, and group structure of
  character functions on a finite Abelian group.
* `Papers.arxiv_2410_01779.spatialOneHot`, `Papers.arxiv_2410_01779.quadActivation`,
  `Papers.arxiv_2410_01779.zeroMeanProj`: One-hot encoding $\mathbf{e}_g \in \mathbb{C}^G$,
  quadratic activation $\sigma(x) = x^2$, and zero-mean projection
  $P_1^\perp = I - \frac{1}{|G|} \mathbf{1}\mathbf{1}^\top$.
* `Papers.arxiv_2410_01779.spatialWeightA`, `Papers.arxiv_2410_01779.spatialWeightB`,
  `Papers.arxiv_2410_01779.spatialWeightC`: Frequency-to-spatial weight expansions
  $\mathbf{w}_{aj} = \sum_{k \neq 0} z_{akj} \boldsymbol{\phi}_k$,
  $\mathbf{w}_{bj} = \sum_{k \neq 0} z_{bkj} \boldsymbol{\phi}_k$, and
  $\mathbf{w}_{cj} = \sum_{k \neq 0} z_{ckj} \overline{\boldsymbol{\phi}_k}$, together with their
  Hermitian real-valuedness properties.
* `Papers.arxiv_2410_01779.rawNetOutput`, `Papers.arxiv_2410_01779.netOutput`,
  `Papers.arxiv_2410_01779.spatialLoss`: Two-layer quadratic network output
  $\mathbf{o}(g_1, g_2)$ and projected spatial $L_2$ loss $\ell$.
* `Papers.arxiv_2410_01779.spatial_cross_term`,
  `Papers.arxiv_2410_01779.spatial_output_energy`,
  `Papers.arxiv_2410_01779.spatial_target_norm_avg`: Analytic evaluations of the target cross
  term, quadratic output energy, and projected one-hot target norm.
* `Papers.arxiv_2410_01779.spatialLoss_eq_spectralLoss`,
  `Papers.arxiv_2410_01779.spatialLoss_eq_spectralLossReal`,
  `Papers.arxiv_2410_01779.spatialLoss_eq_zero_of_sufficient`: Equivalence between the spatial
  $L_2$ loss and the decoupled spectral loss $\ell = d^{-1} \sum_{k \neq 0} \ell_k + (d-1)/d$, and
  vanishing of the spatial loss under the sufficient $0/1$-set condition.

## Source correspondence

* Appendix B, Unlabelled Character Function Lemma and Self-Duality Remark (`proofs2.tex:42-52`):
  `char_norm_eq_one`, `char_map_zero`, `char_map_add`, `card_dualGroup`,
  `nonempty_dualGroup_addEquiv`, `char_neg_apply_eq_star`, `sum_char_mul_star_char`,
  `sum_star_char_mul_char`, `sum_char_mul_char`, `char_orthonormality`,
  `char_zero_apply`, `char_add_apply`, `finiteAbelian_character_properties`.
* Section 3, Problem Setup and Architecture: `spatialOneHot`, `quadActivation`, `zeroMeanProj`,
  `spatialWeightA`, `spatialWeightB`, `spatialWeightC`, `rawNetOutput`, `netOutput`, `spatialLoss`.
* Section 3, Theorem 1 (`thm:analyticform`) and Appendix B proof:
  `spatial_cross_term`, `spatial_output_energy`, `spatial_target_norm_avg`,
  `spatialLoss_eq_spectralLoss`, `spatialLoss_eq_spectralLossReal`,
  `spatialLoss_eq_spectralLoss_self`, `spatialLoss_eq_zero_of_sufficient`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_01779

open scoped BigOperators

/-! ### Character Functions of Finite Abelian Groups -/

/-- The dual character group $\hat{G} = \mathrm{AddChar}\ G\ \mathbb{C}$ of an additive Abelian
group $G$. -/
abbrev DualGroup (G : Type*) [AddCommGroup G] : Type _ :=
  AddChar G ℂ

/-- Every character $\phi \in \hat{G}$ of a finite Abelian group $G$ takes values on the complex
unit circle: $|\phi(g)| = 1$ for all $g \in G$. -/
theorem char_norm_eq_one {G : Type*} [AddCommGroup G] [Finite G]
    (k : AddChar G ℂ) (g : G) :
    ‖k g‖ = 1 :=
  k.norm_apply g

/-- Every character $\phi \in \hat{G}$ maps the identity element $0 \in G$ to $1 \in \mathbb{C}$. -/
theorem char_map_zero {G : Type*} [AddCommGroup G] (k : AddChar G ℂ) :
    k 0 = 1 :=
  k.map_zero_eq_one

/-- Every character $\phi \in \hat{G}$ is a group homomorphism from $(G, +)$ to
$(\mathbb{C}^\times, \cdot)$: $\phi(g_1 + g_2) = \phi(g_1)\phi(g_2)$. -/
theorem char_map_add {G : Type*} [AddCommGroup G] (k : AddChar G ℂ) (g₁ g₂ : G) :
    k (g₁ + g₂) = k g₁ * k g₂ :=
  k.map_add_eq_mul g₁ g₂

/-- The number of character functions of a finite Abelian group $G$ equals $d = |G|$. -/
theorem card_dualGroup (G : Type*) [AddCommGroup G] [Fintype G] :
    Fintype.card (AddChar G ℂ) = Fintype.card G :=
  AddChar.card_eq

/-- Self-duality of finite Abelian groups (`proofs2.tex:51`, Conrad Theorem 3.13): the character
group $\hat{G} = \mathrm{AddChar}\ G\ \mathbb{C}$ of any finite Abelian group $G$ is isomorphic as
an additive group to $G$ itself, so characters $\phi \in \hat{G}$ can be indexed by $G$. -/
theorem nonempty_dualGroup_addEquiv (G : Type*) [AddCommGroup G] [Finite G] :
    Nonempty (AddChar G ℂ ≃+ G) := by
  cases nonempty_fintype G
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  have : DecidableEq ι := Classical.decEq ι
  have : ∀ i, NeZero (n i) := fun i => ⟨(zero_lt_one.trans (hn i)).ne'⟩
  let eP : G ≃+ ((i : ι) → ZMod (n i)) := e.trans (DirectSum.addEquivProd _)
  let toChar : ((i : ι) → ZMod (n i)) →+ AddChar G ℂ :=
    { toFun := fun u =>
        { toFun := fun g => ∏ i : ι, AddChar.zmodAddEquiv (u i) (eP g i)
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun g₁ g₂ => by
            simp_rw [map_add, Pi.add_apply, AddChar.map_add_eq_mul, Finset.prod_mul_distrib] }
      map_zero' := by
        ext g
        change (∏ i : ι, AddChar.zmodAddEquiv ((0 : (i : ι) → ZMod (n i)) i) (eP g i)) = 1
        simp only [Pi.zero_apply, map_zero, AddChar.zero_apply, Finset.prod_const_one]
      map_add' := fun u v => by
        ext g
        change (∏ i : ι, AddChar.zmodAddEquiv ((u + v) i) (eP g i)) =
          (∏ i : ι, AddChar.zmodAddEquiv (u i) (eP g i)) *
            (∏ i : ι, AddChar.zmodAddEquiv (v i) (eP g i))
        simp_rw [Pi.add_apply, map_add, AddChar.add_apply, Finset.prod_mul_distrib] }
  have hinj : Function.Injective toChar :=
    (injective_iff_map_eq_zero toChar).mpr fun u hu => by
      funext i₀
      refine (AddChar.zmodAddEquiv (n := n i₀)).map_eq_zero_iff.mp ?_
      ext y
      let s : (i : ι) → ZMod (n i) := Pi.single i₀ y
      have hy := DFunLike.congr_fun hu (eP.symm s)
      change (∏ i : ι, AddChar.zmodAddEquiv (u i) (eP (eP.symm s) i)) = 1 at hy
      rw [eP.apply_symm_apply] at hy
      have hprod : (∏ i : ι, AddChar.zmodAddEquiv (u i) (s i)) = AddChar.zmodAddEquiv (u i₀) y := by
        rw [Finset.prod_eq_single i₀]
        · simp [s]
        · intro i _ hne
          simp [s, Pi.single_eq_of_ne hne]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ i₀))
      exact (hprod.symm.trans hy).trans (AddChar.zero_apply y).symm
  have hbij : Function.Bijective (toChar.comp eP.toAddMonoidHom) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj.comp eP.injective, (AddChar.card_eq (α := G)).symm⟩
  exact ⟨(AddEquiv.ofBijective (toChar.comp eP.toAddMonoidHom) hbij).symm⟩

/-- For any character $\phi_k \in \hat{G}$ of a finite Abelian group $G$, the inverse character
$\phi_{-k} = -\phi_k$ is the pointwise complex conjugate $\overline{\phi_k}$. -/
theorem char_neg_apply_eq_star {G : Type*} [AddCommGroup G] [Finite G]
    (k : AddChar G ℂ) (g : G) :
    (-k) g = star (k g) := by
  rw [AddChar.neg_apply', AddChar.inv_apply_eq_conj]
  rfl

/-- The trivial character $\phi_0 = 0 \in \hat{G}$ maps every $g \in G$ to $1$. -/
theorem char_zero_apply {G : Type*} [AddCommGroup G] (g : G) :
    (0 : AddChar G ℂ) g = 1 :=
  rfl

/-- Group addition in $\hat{G}$ is pointwise multiplication of character functions:
$\phi_{k_1 + k_2}(g) = \phi_{k_1}(g)\phi_{k_2}(g)$. -/
theorem char_add_apply {G : Type*} [AddCommGroup G] (k₁ k₂ : AddChar G ℂ) (g : G) :
    (k₁ + k₂) g = k₁ g * k₂ g :=
  rfl

/-- Unnormalized orthogonality of characters of a finite Abelian group $G$:
$\sum_{g \in G} \phi_k(g)\overline{\phi_{k'}(g)} = |G| \cdot \mathbb{I}(k = k')$. -/
theorem sum_char_mul_star_char {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq (AddChar G ℂ)] (k k' : AddChar G ℂ) :
    ∑ g : G, k g * star (k' g) = if k = k' then (Fintype.card G : ℂ) else 0 := by
  have hterm : ∀ g : G, k g * star (k' g) = (k - k') g := fun g => by
    rw [sub_eq_add_neg, AddChar.add_apply, char_neg_apply_eq_star]
  simp_rw [hterm, AddChar.sum_eq_ite, sub_eq_zero]

/-- Unnormalized orthogonality with conjugation on the left factor:
$\sum_{g \in G} \overline{\phi_k(g)}\phi_{k'}(g) = |G| \cdot \mathbb{I}(k = k')$. -/
theorem sum_star_char_mul_char {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq (AddChar G ℂ)] (k k' : AddChar G ℂ) :
    ∑ g : G, star (k g) * k' g = if k = k' then (Fintype.card G : ℂ) else 0 := by
  simp_rw [mul_comm (star (k _)), sum_char_mul_star_char, eq_comm]

/-- Sum of the product of two characters over $G$:
$\sum_{g \in G} \phi_{k_1}(g)\phi_{k_2}(g) = |G| \cdot \mathbb{I}(k_1 + k_2 = 0)$. -/
theorem sum_char_mul_char {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq (AddChar G ℂ)] (k₁ k₂ : AddChar G ℂ) :
    ∑ g : G, k₁ g * k₂ g = if k₁ + k₂ = 0 then (Fintype.card G : ℂ) else 0 := by
  have hterm : ∀ g : G, k₁ g * k₂ g = (k₁ + k₂) g := fun _ => rfl
  simp_rw [hterm, AddChar.sum_eq_ite]

/-- Orthonormality of character functions on a finite Abelian group $G$:
$\frac{1}{|G|} \sum_{g \in G} \phi_k(g)\overline{\phi_{k'}(g)} = \mathbb{I}(k = k')$. -/
theorem char_orthonormality {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq (AddChar G ℂ)] (k k' : AddChar G ℂ) :
    ((Fintype.card G : ℂ)⁻¹) * (∑ g : G, k g * star (k' g)) =
      if k = k' then 1 else 0 := by
  have hd : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_char_mul_star_char]
  split_ifs
  · exact inv_mul_cancel₀ hd
  · exact mul_zero _

/-- Combined statement of the three fundamental properties of character functions on a finite
Abelian group $G$:
1. Each $\phi \in \hat{G}$ is a $1$-dimensional unit-circle representation of $G$.
2. There are $|G|$ characters satisfying $\overline{\phi_k} = \phi_{-k}$ and the orthonormality
   relation $\frac{1}{|G|} \sum_{g \in G} \phi_k(g)\overline{\phi_{k'}(g)} = \mathbb{I}(k = k')$.
3. The characters form an Abelian group $\hat{G}$ under pointwise multiplication with identity
   $\phi_0 \equiv 1$ and group law $\phi_{k_1 + k_2}(g) = \phi_{k_1}(g)\phi_{k_2}(g)$. -/
theorem finiteAbelian_character_properties (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq (AddChar G ℂ)] :
    (∀ (k : AddChar G ℂ) (g₁ g₂ : G),
      ‖k g₁‖ = 1 ∧ k 0 = 1 ∧ k (g₁ + g₂) = k g₁ * k g₂) ∧
    (Fintype.card (AddChar G ℂ) = Fintype.card G ∧
      (∀ (k : AddChar G ℂ) (g : G), (-k) g = star (k g)) ∧
      (∀ k k' : AddChar G ℂ,
        ((Fintype.card G : ℂ)⁻¹) * (∑ g : G, k g * star (k' g)) =
          if k = k' then 1 else 0)) ∧
    ((∀ g : G, (0 : AddChar G ℂ) g = 1) ∧
      (∀ (k₁ k₂ : AddChar G ℂ) (g : G), (k₁ + k₂) g = k₁ g * k₂ g)) :=
  ⟨fun k g₁ g₂ => ⟨char_norm_eq_one k g₁, char_map_zero k, char_map_add k g₁ g₂⟩,
   ⟨card_dualGroup G, char_neg_apply_eq_star, char_orthonormality⟩,
   ⟨char_zero_apply, char_add_apply⟩⟩

/-! ### Indexed Character Basis Identities and Parseval Relations -/

/-- Any frequency index group $K$ isomorphic to $\hat{G}$ has cardinality $|K| = |G|$. -/
private theorem card_eq_of_addEquiv_addChar {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] (φ : K ≃+ AddChar G ℂ) :
    Fintype.card K = Fintype.card G :=
  (Fintype.card_congr φ.toEquiv).trans AddChar.card_eq

/-- Under a character basis isomorphism $\varphi : K \simeq_+ \hat{G}$, negating the frequency index
conjugates the character value: $\varphi_{-k}(g) = \overline{\varphi_k(g)}$. -/
private theorem phi_neg_apply {G K : Type*} [AddCommGroup G] [Finite G]
    [AddCommGroup K] (φ : K ≃+ AddChar G ℂ) (k : K) (g : G) :
    (φ (-k)) g = star ((φ k) g) := by
  rw [map_neg, char_neg_apply_eq_star]

/-- Sum of an indexed character $\varphi_k$ over $G$:
$\sum_{g \in G} \varphi_k(g) = |G| \cdot \mathbb{I}(k = 0)$. -/
private theorem sum_phi_eq_ite {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [DecidableEq K] (φ : K ≃+ AddChar G ℂ) (k : K) :
    ∑ g : G, (φ k) g = if k = 0 then (Fintype.card G : ℂ) else 0 := by
  classical
  rw [AddChar.sum_eq_ite (φ k)]
  have hk : (φ k = 0) ↔ (k = 0) := map_eq_zero_iff φ φ.injective
  by_cases h : k = 0 <;> simp [hk, h]

/-- Sum of a conjugated indexed character $\overline{\varphi_k}$ over $G$:
$\sum_{g \in G} \overline{\varphi_k(g)} = |G| \cdot \mathbb{I}(k = 0)$. -/
private theorem sum_star_phi_eq_ite {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [DecidableEq K] (φ : K ≃+ AddChar G ℂ) (k : K) :
    ∑ g : G, star ((φ k) g) = if k = 0 then (Fintype.card G : ℂ) else 0 := by
  simp_rw [← phi_neg_apply φ k, sum_phi_eq_ite φ (-k), neg_eq_zero]

/-- Orthogonality of indexed characters $\varphi_k$ and $\varphi_{k'}$:
$\sum_{g \in G} \varphi_k(g)\overline{\varphi_{k'}(g)} = |G| \cdot \mathbb{I}(k = k')$. -/
private theorem sum_phi_mul_star_phi {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [DecidableEq K] (φ : K ≃+ AddChar G ℂ) (k k' : K) :
    ∑ g : G, (φ k) g * star ((φ k') g) =
      if k = k' then (Fintype.card G : ℂ) else 0 := by
  classical
  rw [sum_char_mul_star_char (φ k) (φ k')]
  have hk : (φ k = φ k') ↔ (k = k') := φ.injective.eq_iff
  by_cases h : k = k' <;> simp [hk, h]

/-- Orthogonality of indexed characters with conjugation on the left factor:
$\sum_{g \in G} \overline{\varphi_k(g)}\varphi_{k'}(g) = |G| \cdot \mathbb{I}(k = k')$. -/
private theorem sum_star_phi_mul_phi {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [DecidableEq K] (φ : K ≃+ AddChar G ℂ) (k k' : K) :
    ∑ g : G, star ((φ k) g) * (φ k') g =
      if k = k' then (Fintype.card G : ℂ) else 0 := by
  simp_rw [mul_comm (star ((φ k) _)), sum_phi_mul_star_phi, eq_comm]

private theorem ofReal_norm_sq_eq_star_mul (w : ℂ) :
    (‖w‖ : ℂ) ^ 2 = star w * w := by
  have h1 : (‖w‖ : ℝ) ^ 2 = Complex.normSq w := (Complex.normSq_eq_norm_sq w).symm
  have h2 : ((‖w‖ : ℂ) ^ 2) = (Complex.normSq w : ℂ) := by
    exact_mod_cast h1
  rw [h2, ← Complex.mul_conj, mul_comm]
  rfl

private theorem re_ofReal_sq (x : ℝ) : ((x : ℂ) ^ 2).re = x ^ 2 := by
  norm_cast

/-- One-dimensional Parseval identity for a linear combination of indexed characters over any
subset $s \subseteq K$:
$\sum_{g \in G} \|\sum_{k \in s} f(k)\varphi_k(g)\|^2 = |G| \sum_{k \in s} \|f(k)\|^2$. -/
private theorem sum_norm_sq_char_comb {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] (φ : K ≃+ AddChar G ℂ) (s : Finset K) (f : K → ℂ) :
    ∑ g : G, (‖∑ k ∈ s, f k * (φ k) g‖ : ℂ) ^ 2 =
      (Fintype.card G : ℂ) * ∑ k ∈ s, (‖f k‖ : ℂ) ^ 2 := by
  classical
  simp_rw [ofReal_norm_sq_eq_star_mul, star_sum, star_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  have hswap :
      ∑ k ∈ s, ∑ g : G, ∑ k' ∈ s,
          (star ((φ k) g) * star (f k)) * (f k' * (φ k') g) =
        ∑ k ∈ s, ∑ k' ∈ s,
          (star (f k) * f k') * ∑ g : G, star ((φ k) g) * (φ k') g := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  rw [hswap]
  simp_rw [sum_star_phi_mul_phi]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte]
    ring
  · intro k' _ hk'
    have hne : ¬(k = k') := fun h => hk' h.symm
    simp [hne]
  · intro hnotmem
    exact False.elim (hnotmem hk)

/-- One-dimensional Parseval identity for a linear combination of conjugated indexed characters
over any subset $s \subseteq K$:
$\sum_{g \in G} \|\sum_{k \in s} f(k)\overline{\varphi_k(g)}\|^2 =
|G| \sum_{k \in s} \|f(k)\|^2$. -/
private theorem sum_norm_sq_star_char_comb {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] (φ : K ≃+ AddChar G ℂ) (s : Finset K) (f : K → ℂ) :
    ∑ g : G, (‖∑ k ∈ s, f k * star ((φ k) g)‖ : ℂ) ^ 2 =
      (Fintype.card G : ℂ) * ∑ k ∈ s, (‖f k‖ : ℂ) ^ 2 := by
  classical
  simp_rw [ofReal_norm_sq_eq_star_mul, star_sum, star_mul, star_star, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  have hswap :
      ∑ k ∈ s, ∑ g : G, ∑ k' ∈ s,
          ((φ k) g * star (f k)) * (f k' * star ((φ k') g)) =
        ∑ k ∈ s, ∑ k' ∈ s,
          (star (f k) * f k') * ∑ g : G, (φ k) g * star ((φ k') g) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  rw [hswap]
  simp_rw [sum_phi_mul_star_phi]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte]
    ring
  · intro k' _ hk'
    have hne : ¬(k = k') := fun h => hk' h.symm
    simp [hne]
  · intro hnotmem
    exact False.elim (hnotmem hk)

/-- Two-dimensional Parseval identity on $G \times G$ for a 2D character expansion
$\sum_{m_1, m_2 \in K} C(m_1, m_2)\varphi_{m_1}(g_1)\varphi_{m_2}(g_2)$. -/
private theorem sum_norm_sq_char_comb_2d {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K]
    (φ : K ≃+ AddChar G ℂ) (C : K → K → ℂ) :
    ∑ g₁ : G, ∑ g₂ : G,
        (‖∑ m₁ : K, ∑ m₂ : K, C m₁ m₂ * (φ m₁) g₁ * (φ m₂) g₂‖ : ℂ) ^ 2 =
      ((Fintype.card G : ℂ) ^ 2) *
        ∑ m₁ : K, ∑ m₂ : K, (‖C m₁ m₂‖ : ℂ) ^ 2 := by
  have hinner : ∀ g₁ g₂ : G,
      (∑ m₁ : K, ∑ m₂ : K, C m₁ m₂ * (φ m₁) g₁ * (φ m₂) g₂) =
        ∑ m₂ : K, (∑ m₁ : K, C m₁ m₂ * (φ m₁) g₁) * (φ m₂) g₂ := fun g₁ g₂ => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [Finset.sum_mul]
  simp_rw [hinner, sum_norm_sq_char_comb φ Finset.univ]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [sum_norm_sq_char_comb φ Finset.univ, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  ring

/-! ### Spatial Network Architecture and Zero-Mean Projection -/

/-- One-hot representation $\mathbf{e}_g \in \mathbb{C}^G$ of a group element $g \in G$. -/
def spatialOneHot {G : Type*} [DecidableEq G] (g : G) : G → ℂ :=
  fun g' => if g' = g then 1 else 0

@[simp]
theorem spatialOneHot_apply {G : Type*} [DecidableEq G] (g g' : G) :
    spatialOneHot g g' = if g' = g then 1 else 0 :=
  rfl

theorem star_spatialOneHot {G : Type*} [DecidableEq G] (g g' : G) :
    star (spatialOneHot g g') = spatialOneHot g g' := by
  unfold spatialOneHot
  split_ifs <;> simp

theorem sum_spatialOneHot {G : Type*} [Fintype G] [DecidableEq G] (g : G) :
    ∑ g' : G, spatialOneHot g g' = 1 := by
  simp [spatialOneHot]

theorem sum_spatialOneHot_mul {G : Type*} [Fintype G] [DecidableEq G]
    (g₀ : G) (v : G → ℂ) :
    ∑ g : G, spatialOneHot g₀ g * v g = v g₀ := by
  simp [spatialOneHot]

/-- Quadratic activation function $\sigma(x) = x^2$. -/
def quadActivation (x : ℂ) : ℂ :=
  x ^ 2

@[simp]
theorem quadActivation_apply (x : ℂ) :
    quadActivation x = x ^ 2 :=
  rfl

/-- Zero-mean projection $P_1^\perp = I - \frac{1}{|G|}\mathbf{1}\mathbf{1}^\top$ on
$\mathbb{C}^G$. -/
noncomputable def zeroMeanProj {G : Type*} [Fintype G] (v : G → ℂ) : G → ℂ :=
  fun g => v g - ((Fintype.card G : ℂ)⁻¹) * ∑ g' : G, v g'

theorem zeroMeanProj_apply {G : Type*} [Fintype G] (v : G → ℂ) (g : G) :
    zeroMeanProj v g = v g - ((Fintype.card G : ℂ)⁻¹) * ∑ g' : G, v g' :=
  rfl

theorem zeroMeanProj_add {G : Type*} [Fintype G] (u v : G → ℂ) :
    zeroMeanProj (fun g => u g + v g) = fun g => zeroMeanProj u g + zeroMeanProj v g := by
  funext g
  simp only [zeroMeanProj_apply, Finset.sum_add_distrib]
  ring

theorem zeroMeanProj_sub {G : Type*} [Fintype G] (u v : G → ℂ) :
    zeroMeanProj (fun g => u g - v g) = fun g => zeroMeanProj u g - zeroMeanProj v g := by
  funext g
  simp only [zeroMeanProj_apply, Finset.sum_sub_distrib]
  ring

theorem zeroMeanProj_smul {G : Type*} [Fintype G] (c : ℂ) (v : G → ℂ) :
    zeroMeanProj (fun g => c * v g) = fun g => c * zeroMeanProj v g := by
  funext g
  simp only [zeroMeanProj_apply, ← Finset.mul_sum]
  ring

theorem zeroMeanProj_eq_self_of_sum_eq_zero {G : Type*} [Fintype G] {v : G → ℂ}
    (hsum : ∑ g : G, v g = 0) :
    zeroMeanProj v = v := by
  funext g
  simp [zeroMeanProj_apply, hsum]

/-- The zero-mean projection $P_1^\perp v$ has total sum $0$ over any finite Abelian group $G$. -/
@[simp]
theorem sum_zeroMeanProj {G : Type*} [AddCommGroup G] [Fintype G] (v : G → ℂ) :
    ∑ g : G, zeroMeanProj v g = 0 := by
  have hd : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [zeroMeanProj_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul, sub_self]

/-- The zero-mean projection $P_1^\perp$ is idempotent: $P_1^\perp(P_1^\perp v) = P_1^\perp v$. -/
@[simp]
theorem zeroMeanProj_idem {G : Type*} [AddCommGroup G] [Fintype G] (v : G → ℂ) :
    zeroMeanProj (zeroMeanProj v) = zeroMeanProj v :=
  zeroMeanProj_eq_self_of_sum_eq_zero (sum_zeroMeanProj v)

/-- If $v : G \to \mathbb{C}$ is pointwise real ($\overline{v(g)} = v(g)$), then so is
$P_1^\perp v$. -/
theorem star_zeroMeanProj_of_star_eq {G : Type*} [Fintype G] {v : G → ℂ}
    (hv : ∀ g : G, star (v g) = v g) (g : G) :
    star (zeroMeanProj v g) = zeroMeanProj v g := by
  simp only [zeroMeanProj_apply, star_sub, star_mul, star_inv₀, star_natCast, star_sum, hv]
  ring

/-- Action of the zero-mean projection $P_1^\perp$ on a character function $\phi_k$:
$P_1^\perp \phi_0 = 0$ and $P_1^\perp \phi_k = \phi_k$ for $k \neq 0$. -/
theorem zeroMeanProj_char {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq (AddChar G ℂ)] (k : AddChar G ℂ) :
    zeroMeanProj (fun g => k g) = if k = 0 then 0 else fun g => k g := by
  have hd : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  funext g
  simp only [zeroMeanProj_apply, AddChar.sum_eq_ite]
  split_ifs with hk
  · subst hk
    simp [hd]
  · simp

/-- Action of the zero-mean projection $P_1^\perp$ on a conjugated character function
$\overline{\phi_k}$: $P_1^\perp \overline{\phi_0} = 0$ and
$P_1^\perp \overline{\phi_k} = \overline{\phi_k}$ for $k \neq 0$. -/
theorem zeroMeanProj_star_char {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq (AddChar G ℂ)] (k : AddChar G ℂ) :
    zeroMeanProj (fun g => star (k g)) = if k = 0 then 0 else fun g => star (k g) := by
  have hneg : (fun g => star (k g)) = fun g => (-k) g := by
    funext g
    exact (char_neg_apply_eq_star k g).symm
  rw [hneg, zeroMeanProj_char (-k)]
  by_cases hk : k = 0 <;> simp [hk]

/-- Self-adjointness and idempotence of $P_1^\perp$ with respect to the complex inner product:
$\sum_{g \in G} \overline{(P_1^\perp u)(g)} (P_1^\perp v)(g) =
\sum_{g \in G} \overline{u(g)} (P_1^\perp v)(g)$. -/
theorem sum_star_zeroMeanProj_mul {G : Type*} [AddCommGroup G] [Fintype G]
    (u v : G → ℂ) :
    ∑ g : G, star (zeroMeanProj u g) * zeroMeanProj v g =
      ∑ g : G, star (u g) * zeroMeanProj v g := by
  have hsub : ∀ g : G,
      star (zeroMeanProj u g) * zeroMeanProj v g =
        star (u g) * zeroMeanProj v g -
          star (((Fintype.card G : ℂ)⁻¹) * ∑ g' : G, u g') * zeroMeanProj v g := fun g => by
    rw [zeroMeanProj_apply u g, star_sub, sub_mul]
  simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_zeroMeanProj v, mul_zero, sub_zero]

/-- Complex squared-norm sum of $P_1^\perp v$:
$\sum_{g \in G} (\|(P_1^\perp v)(g)\| : \mathbb{C})^2 =
\sum_{g \in G} \overline{v(g)} (P_1^\perp v)(g)$. -/
theorem sum_norm_sq_zeroMeanProj_complex {G : Type*} [AddCommGroup G] [Fintype G]
    (v : G → ℂ) :
    ∑ g : G, (‖zeroMeanProj v g‖ : ℂ) ^ 2 =
      ∑ g : G, star (v g) * zeroMeanProj v g := by
  simp_rw [ofReal_norm_sq_eq_star_mul]
  exact sum_star_zeroMeanProj_mul v v

/-- Real squared-norm sum of $P_1^\perp v$:
$\sum_{g \in G} \|(P_1^\perp v)(g)\|^2 =
\mathrm{Re}\left(\sum_{g \in G} \overline{v(g)} (P_1^\perp v)(g)\right)$. -/
theorem sum_zeroMeanProj_mul_self {G : Type*} [AddCommGroup G] [Fintype G]
    (v : G → ℂ) :
    ∑ g : G, ‖zeroMeanProj v g‖ ^ 2 =
      (∑ g : G, star (v g) * zeroMeanProj v g).re := by
  have h := congrArg Complex.re (sum_norm_sq_zeroMeanProj_complex v)
  simpa only [Complex.re_sum, re_ofReal_sq] using h

/-- For any group element $g_0 \in G$, the zero-mean projected one-hot vector
$P_1^\perp \mathbf{e}_{g_0}$ has squared $L_2$ norm $(|G| - 1) / |G|$. -/
theorem sum_spatialOneHot_zeroMeanProj {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (g₀ : G) :
    ∑ g : G, ‖zeroMeanProj (spatialOneHot g₀) g‖ ^ 2 =
      ((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ) := by
  have hdC : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_zeroMeanProj_mul_self]
  have hsum :
      ∑ g : G, star (spatialOneHot g₀ g) * zeroMeanProj (spatialOneHot g₀) g =
        (1 : ℂ) - ((Fintype.card G : ℂ)⁻¹) := by
    simp_rw [star_spatialOneHot]
    rw [sum_spatialOneHot_mul, zeroMeanProj_apply, sum_spatialOneHot, mul_one]
    simp
  have hcast :
      (1 : ℂ) - ((Fintype.card G : ℂ)⁻¹) =
        ((((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ) : ℝ) : ℂ) := by
    push_cast
    field_simp [hdC]
  rw [hsum, hcast, Complex.ofReal_re]

/-- Complex-cast version of `sum_spatialOneHot_zeroMeanProj`. -/
theorem sum_spatialOneHot_zeroMeanProj_complex {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (g₀ : G) :
    ∑ g : G, (‖zeroMeanProj (spatialOneHot g₀) g‖ : ℂ) ^ 2 =
      ((Fintype.card G : ℂ) - 1) / (Fintype.card G : ℂ) := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (sum_spatialOneHot_zeroMeanProj g₀)
  simpa using h

/-! ### Frequency-to-Spatial Weight Transform and Hermitian Reality -/

/-- First-layer spatial weight vector $\mathbf{w}_{aj}(g) = \sum_{k \neq 0} z_{akj}\varphi_k(g)$
for input bank $a$ and hidden node $j$. -/
noncomputable def spatialWeightA {G K : Type*} [AddCommGroup G] [AddCommGroup K]
    [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) (z : RawWeight K q) (j : Fin q) (g : G) : ℂ :=
  ∑ k ∈ Finset.univ.erase (0 : K), z .a k j * (φ k) g

/-- First-layer spatial weight vector $\mathbf{w}_{bj}(g) = \sum_{k \neq 0} z_{bkj}\varphi_k(g)$
for input bank $b$ and hidden node $j$. -/
noncomputable def spatialWeightB {G K : Type*} [AddCommGroup G] [AddCommGroup K]
    [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) (z : RawWeight K q) (j : Fin q) (g : G) : ℂ :=
  ∑ k ∈ Finset.univ.erase (0 : K), z .b k j * (φ k) g

/-- Second-layer spatial weight vector
$\mathbf{w}_{cj}(g) = \sum_{k \neq 0} z_{ckj}\overline{\varphi_k(g)}$ for output bank $c$ and
hidden node $j$. -/
noncomputable def spatialWeightC {G K : Type*} [AddCommGroup G] [AddCommGroup K]
    [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) (z : RawWeight K q) (j : Fin q) (g : G) : ℂ :=
  ∑ k ∈ Finset.univ.erase (0 : K), z .c k j * star ((φ k) g)

/-- Under `z.IsZeroDC` ($z_{p,0,j} = 0$), the nonzero-frequency sum defining `spatialWeightA` equals
the full sum over all $k \in K$. -/
theorem spatialWeightA_eq_sum_univ_of_isZeroDC {G K : Type*} [AddCommGroup G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) {z : RawWeight K q} (hDC : z.IsZeroDC) (j : Fin q) (g : G) :
    spatialWeightA φ z j g = ∑ k : K, z .a k j * (φ k) g := by
  unfold spatialWeightA
  rw [← Finset.add_sum_erase Finset.univ (fun k => z .a k j * (φ k) g) (Finset.mem_univ 0),
    hDC .a j, zero_mul, zero_add]

/-- Under `z.IsZeroDC` ($z_{p,0,j} = 0$), the nonzero-frequency sum defining `spatialWeightB` equals
the full sum over all $k \in K$. -/
theorem spatialWeightB_eq_sum_univ_of_isZeroDC {G K : Type*} [AddCommGroup G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) {z : RawWeight K q} (hDC : z.IsZeroDC) (j : Fin q) (g : G) :
    spatialWeightB φ z j g = ∑ k : K, z .b k j * (φ k) g := by
  unfold spatialWeightB
  rw [← Finset.add_sum_erase Finset.univ (fun k => z .b k j * (φ k) g) (Finset.mem_univ 0),
    hDC .b j, zero_mul, zero_add]

/-- Under `z.IsZeroDC` ($z_{p,0,j} = 0$), the nonzero-frequency sum defining `spatialWeightC` equals
the full sum over all $k \in K$. -/
theorem spatialWeightC_eq_sum_univ_of_isZeroDC {G K : Type*} [AddCommGroup G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) {z : RawWeight K q} (hDC : z.IsZeroDC) (j : Fin q) (g : G) :
    spatialWeightC φ z j g = ∑ k : K, z .c k j * star ((φ k) g) := by
  unfold spatialWeightC
  rw [← Finset.add_sum_erase Finset.univ (fun k => z .c k j * star ((φ k) g))
    (Finset.mem_univ 0), hDC .c j, zero_mul, zero_add]

/-- If the Fourier weight $\mathbf{z}$ satisfies the Hermitian symmetry constraint
$z_{p,-k,j} = \overline{z_{pkj}}$, then $\mathbf{w}_{aj}(g)$ is real
($\overline{\mathbf{w}_{aj}(g)} = \mathbf{w}_{aj}(g)$). -/
theorem star_spatialWeightA_of_isHermitian {G K : Type*} [AddCommGroup G] [Finite G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) {z : RawWeight K q} (hz : z.IsHermitian) (j : Fin q) (g : G) :
    star (spatialWeightA φ z j g) = spatialWeightA φ z j g := by
  unfold spatialWeightA
  rw [star_sum]
  have hneg :
      ∑ k ∈ Finset.univ.erase (0 : K), star (z .a k j * (φ k) g) =
        ∑ k ∈ Finset.univ.erase (0 : K), z .a (-k) j * (φ (-k)) g := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_mul, ← hz .a k j, ← phi_neg_apply φ k g, mul_comm]
  rw [hneg]
  refine Finset.sum_equiv (Equiv.neg K) (fun k => ?_) (fun _ _ => rfl)
  simp [Finset.mem_erase, neg_eq_zero]

/-- If the Fourier weight $\mathbf{z}$ is Hermitian, then $\mathbf{w}_{bj}(g)$ is real
($\overline{\mathbf{w}_{bj}(g)} = \mathbf{w}_{bj}(g)$). -/
theorem star_spatialWeightB_of_isHermitian {G K : Type*} [AddCommGroup G] [Finite G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) {z : RawWeight K q} (hz : z.IsHermitian) (j : Fin q) (g : G) :
    star (spatialWeightB φ z j g) = spatialWeightB φ z j g := by
  unfold spatialWeightB
  rw [star_sum]
  have hneg :
      ∑ k ∈ Finset.univ.erase (0 : K), star (z .b k j * (φ k) g) =
        ∑ k ∈ Finset.univ.erase (0 : K), z .b (-k) j * (φ (-k)) g := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_mul, ← hz .b k j, ← phi_neg_apply φ k g, mul_comm]
  rw [hneg]
  refine Finset.sum_equiv (Equiv.neg K) (fun k => ?_) (fun _ _ => rfl)
  simp [Finset.mem_erase, neg_eq_zero]

/-- If the Fourier weight $\mathbf{z}$ is Hermitian, then $\mathbf{w}_{cj}(g)$ is real
($\overline{\mathbf{w}_{cj}(g)} = \mathbf{w}_{cj}(g)$). -/
theorem star_spatialWeightC_of_isHermitian {G K : Type*} [AddCommGroup G] [Finite G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) {z : RawWeight K q} (hz : z.IsHermitian) (j : Fin q) (g : G) :
    star (spatialWeightC φ z j g) = spatialWeightC φ z j g := by
  unfold spatialWeightC
  rw [star_sum]
  have hneg :
      ∑ k ∈ Finset.univ.erase (0 : K), star (z .c k j * star ((φ k) g)) =
        ∑ k ∈ Finset.univ.erase (0 : K), z .c (-k) j * star ((φ (-k)) g) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_mul, star_star, ← hz .c k j, phi_neg_apply φ k g, star_star, mul_comm]
  rw [hneg]
  refine Finset.sum_equiv (Equiv.neg K) (fun k => ?_) (fun _ _ => rfl)
  simp [Finset.mem_erase, neg_eq_zero]

/-- Each output weight vector $\mathbf{w}_{cj}$ has mean $0$ over $G$ because the $k = 0$ frequency
is excluded. -/
theorem sum_spatialWeightC {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) (z : RawWeight K q) (j : Fin q) :
    ∑ g : G, spatialWeightC φ z j g = 0 := by
  unfold spatialWeightC
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
  rw [← Finset.mul_sum, sum_star_phi_eq_ite φ k]
  simp [hk0]

/-- Because $\mathbf{w}_{cj}$ excludes the constant mode $k = 0$, it is invariant under the
zero-mean projection: $P_1^\perp \mathbf{w}_{cj} = \mathbf{w}_{cj}$. -/
@[simp]
theorem zeroMeanProj_spatialWeightC {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) (z : RawWeight K q) (j : Fin q) :
    zeroMeanProj (spatialWeightC φ z j) = spatialWeightC φ z j :=
  zeroMeanProj_eq_self_of_sum_eq_zero (sum_spatialWeightC φ z j)

/-! ### Two-Layer Quadratic Network Output and Spatial $L_2$ Loss -/

/-- Two-layer quadratic network output
$\mathbf{o}(g_1, g_2)(g) = \sum_{j=1}^q \mathbf{w}_{cj}(g)\sigma(\mathbf{w}_{aj}(g_1) +
\mathbf{w}_{bj}(g_2))$ for a raw weight tensor $\mathbf{z} \in \mathcal{Z}_q$. -/
noncomputable def rawNetOutput {G K : Type*} [AddCommGroup G] [AddCommGroup K]
    [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) (z : RawWeight K q) (g₁ g₂ : G) (g : G) : ℂ :=
  ∑ j : Fin q,
    spatialWeightC φ z j g *
      quadActivation (spatialWeightA φ z j g₁ + spatialWeightB φ z j g₂)

/-- The raw network output $\mathbf{o}(g_1, g_2)$ is invariant under hidden-node permutations. -/
theorem rawNetOutput_congr_equiv {G K : Type*} [AddCommGroup G] [AddCommGroup K]
    [Fintype K] [DecidableEq K] {q₁ q₂ : ℕ}
    (φ : K ≃+ AddChar G ℂ) (z₁ : RawWeight K q₁) (z₂ : RawWeight K q₂)
    (e : Fin q₂ ≃ Fin q₁) (h : ∀ p k j, z₂ p k j = z₁ p k (e j))
    (g₁ g₂ g : G) :
    rawNetOutput φ z₁ g₁ g₂ g = rawNetOutput φ z₂ g₁ g₂ g := by
  unfold rawNetOutput
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hA : spatialWeightA φ z₂ j g₁ = spatialWeightA φ z₁ (e j) g₁ := by
    unfold spatialWeightA
    refine Finset.sum_congr rfl fun k _ => by rw [h .a k j]
  have hB : spatialWeightB φ z₂ j g₂ = spatialWeightB φ z₁ (e j) g₂ := by
    unfold spatialWeightB
    refine Finset.sum_congr rfl fun k _ => by rw [h .b k j]
  have hC : spatialWeightC φ z₂ j g = spatialWeightC φ z₁ (e j) g := by
    unfold spatialWeightC
    refine Finset.sum_congr rfl fun k _ => by rw [h .c k j]
  rw [hA, hB, hC]

/-- Two-layer quadratic network output $\mathbf{o}(g_1, g_2)(g)$ lifted to the quotient weight space
$\mathcal{Z}$ (`WeightSpace K`). -/
noncomputable def netOutput {G K : Type*} [AddCommGroup G] [AddCommGroup K]
    [Fintype K] [DecidableEq K]
    (φ : K ≃+ AddChar G ℂ) (z : WeightSpace K) (g₁ g₂ : G) (g : G) : ℂ :=
  Quotient.liftOn z (fun w => rawNetOutput φ w.val g₁ g₂ g) fun w₁ w₂ h => by
    rcases PackedWeight.exists_equiv_of_permRel h with ⟨e, he⟩
    exact rawNetOutput_congr_equiv φ w₁.val w₂.val e he g₁ g₂ g

@[simp]
theorem netOutput_ofRaw {G K : Type*} [AddCommGroup G] [AddCommGroup K]
    [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) (z : RawWeight K q) (g₁ g₂ g : G) :
    netOutput φ (WeightSpace.ofRaw z) g₁ g₂ g = rawNetOutput φ z g₁ g₂ g :=
  rfl

/-- If the raw Fourier weight $\mathbf{z}$ is Hermitian, then the raw network output
$\mathbf{o}(g_1, g_2)(g)$ is real
($\overline{\mathbf{o}(g_1, g_2)(g)} = \mathbf{o}(g_1, g_2)(g)$). -/
theorem star_rawNetOutput_of_isHermitian {G K : Type*} [AddCommGroup G] [Finite G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) {z : RawWeight K q} (hz : z.IsHermitian) (g₁ g₂ g : G) :
    star (rawNetOutput φ z g₁ g₂ g) = rawNetOutput φ z g₁ g₂ g := by
  unfold rawNetOutput quadActivation
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul, star_pow, star_add,
    star_spatialWeightC_of_isHermitian φ hz j g,
    star_spatialWeightA_of_isHermitian φ hz j g₁,
    star_spatialWeightB_of_isHermitian φ hz j g₂,
    mul_comm]

/-- If the weight $\mathbf{z} \in \mathcal{Z}$ is Hermitian, then the network output
$\mathbf{o}(g_1, g_2)(g)$ is real
($\overline{\mathbf{o}(g_1, g_2)(g)} = \mathbf{o}(g_1, g_2)(g)$). -/
theorem star_netOutput_of_isHermitian {G K : Type*} [AddCommGroup G] [Finite G]
    [AddCommGroup K] [Fintype K] [DecidableEq K]
    (φ : K ≃+ AddChar G ℂ) {z : WeightSpace K} (hz : z.IsHermitian) (g₁ g₂ g : G) :
    star (netOutput φ z g₁ g₂ g) = netOutput φ z g₁ g₂ g := by
  induction z using WeightSpace.ind with
  | ofRaw _ z =>
    exact star_rawNetOutput_of_isHermitian φ hz g₁ g₂ g

/-- The raw network output $\mathbf{o}(g_1, g_2)$ has zero mean over $g \in G$. -/
theorem sum_rawNetOutput {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) (z : RawWeight K q) (g₁ g₂ : G) :
    ∑ g : G, rawNetOutput φ z g₁ g₂ g = 0 := by
  unfold rawNetOutput
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_mul, sum_spatialWeightC φ z j, zero_mul]

/-- The raw network output is invariant under the zero-mean projection $P_1^\perp$:
$P_1^\perp \mathbf{o}(g_1, g_2) = \mathbf{o}(g_1, g_2)$. -/
@[simp]
theorem zeroMeanProj_rawNetOutput {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) (z : RawWeight K q) (g₁ g₂ : G) :
    zeroMeanProj (rawNetOutput φ z g₁ g₂) = rawNetOutput φ z g₁ g₂ :=
  zeroMeanProj_eq_self_of_sum_eq_zero (sum_rawNetOutput φ z g₁ g₂)

/-- The network output $\mathbf{o}(g_1, g_2)$ on $\mathcal{Z}$ is invariant under the zero-mean
projection $P_1^\perp$: $P_1^\perp \mathbf{o}(g_1, g_2) = \mathbf{o}(g_1, g_2)$. -/
@[simp]
theorem zeroMeanProj_netOutput {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] [DecidableEq K]
    (φ : K ≃+ AddChar G ℂ) (z : WeightSpace K) (g₁ g₂ : G) :
    zeroMeanProj (netOutput φ z g₁ g₂) = netOutput φ z g₁ g₂ := by
  induction z using WeightSpace.ind with
  | ofRaw _ z =>
    exact zeroMeanProj_rawNetOutput φ z g₁ g₂

/-- Projected spatial $L_2$ loss
$$\ell = \mathbb{E}_{g_1, g_2 \in G}
  \left\|P_1^\perp\left(\frac{1}{2|G|}\mathbf{o}(g_1, g_2) -
    \mathbf{e}_{g_1 + g_2}\right)\right\|^2$$
of the two-layer quadratic network on group multiplication in $G$. -/
noncomputable def spatialLoss {G K : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup K] [Fintype K] [DecidableEq K]
    (φ : K ≃+ AddChar G ℂ) (z : WeightSpace K) : ℝ :=
  ((Fintype.card G : ℝ) ^ 2)⁻¹ *
    ∑ g₁ : G, ∑ g₂ : G, ∑ g : G,
      ‖zeroMeanProj
        (fun g' => ((2 * (Fintype.card G : ℂ))⁻¹) * netOutput φ z g₁ g₂ g' -
          spatialOneHot (g₁ + g₂) g') g‖ ^ 2

/-! ### Frequency Decomposition of the Network Output and Analytic Loss Terms -/

/-- Frequency-$k$ component
$F_k(g_1, g_2) = \sum_j z_{ckj}(\mathbf{w}_{aj}(g_1) + \mathbf{w}_{bj}(g_2))^2$ of the raw network
output $\mathbf{o}(g_1, g_2)(g) = \sum_{k \neq 0} F_k(g_1, g_2)\overline{\varphi_k(g)}$. -/
private noncomputable def rawFreqOutput {G K : Type*} [AddCommGroup G] [AddCommGroup K]
    [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) (z : RawWeight K q) (k : K) (g₁ g₂ : G) : ℂ :=
  ∑ j : Fin q,
    z .c k j * quadActivation (spatialWeightA φ z j g₁ + spatialWeightB φ z j g₂)

private theorem rawNetOutput_eq_sum_rawFreqOutput {G K : Type*} [AddCommGroup G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) (z : RawWeight K q) (g₁ g₂ g : G) :
    rawNetOutput φ z g₁ g₂ g =
      ∑ k ∈ Finset.univ.erase (0 : K), rawFreqOutput φ z k g₁ g₂ * star ((φ k) g) := by
  unfold rawNetOutput rawFreqOutput spatialWeightC
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- 1D Fourier inversion for $\mathbf{w}_{aj}$: for $k \neq 0$,
$\sum_{g \in G} \mathbf{w}_{aj}(g)\overline{\varphi_k(g)} = |G| z_{akj}$. -/
private theorem sum_spatialWeightA_mul_star_phi {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) (z : RawWeight K q) (j : Fin q) {k : K}
    (hk : k ∈ Finset.univ.erase (0 : K)) :
    ∑ g : G, spatialWeightA φ z j g * star ((φ k) g) =
      (Fintype.card G : ℂ) * z .a k j := by
  unfold spatialWeightA
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ k' ∈ Finset.univ.erase (0 : K),
      ∑ g : G, z .a k' j * (φ k') g * star ((φ k) g) =
        z .a k' j * if k' = k then (Fintype.card G : ℂ) else 0 := fun k' _ => by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, sum_phi_mul_star_phi]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single k]
  · simp [mul_comm]
  · intro k' _ hk'
    simp [hk']
  · intro hnotmem
    exact False.elim (hnotmem hk)

/-- 1D Fourier inversion for $\mathbf{w}_{bj}$: for $k \neq 0$,
$\sum_{g \in G} \mathbf{w}_{bj}(g)\overline{\varphi_k(g)} = |G| z_{bkj}$. -/
private theorem sum_spatialWeightB_mul_star_phi {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) (z : RawWeight K q) (j : Fin q) {k : K}
    (hk : k ∈ Finset.univ.erase (0 : K)) :
    ∑ g : G, spatialWeightB φ z j g * star ((φ k) g) =
      (Fintype.card G : ℂ) * z .b k j := by
  unfold spatialWeightB
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ k' ∈ Finset.univ.erase (0 : K),
      ∑ g : G, z .b k' j * (φ k') g * star ((φ k) g) =
        z .b k' j * if k' = k then (Fintype.card G : ℂ) else 0 := fun k' _ => by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, sum_phi_mul_star_phi]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single k]
  · simp [mul_comm]
  · intro k' _ hk'
    simp [hk']
  · intro hnotmem
    exact False.elim (hnotmem hk)

/-- For $k \neq 0$, averaging $F_k(g_1, g_2)\overline{\varphi_k(g_1 + g_2)}$ over
$(g_1, g_2) \in G \times G$ yields $2 |G|^2 r_{kkk}(\mathbf{z})$. -/
private theorem sum_rawFreqOutput_mul_star_phi_add {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) (z : RawWeight K q) {k : K}
    (hk : k ∈ Finset.univ.erase (0 : K)) :
    ∑ g₁ : G, ∑ g₂ : G, rawFreqOutput φ z k g₁ g₂ * star ((φ k) (g₁ + g₂)) =
      2 * ((Fintype.card G : ℂ) ^ 2) * spCross k k k (WeightSpace.ofRaw z) := by
  have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
  unfold rawFreqOutput quadActivation
  simp_rw [Finset.sum_mul, char_map_add, star_mul]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := G)) (t := Finset.univ (α := Fin q))]
  have hper_j : ∀ j : Fin q,
      ∑ g₁ : G, ∑ g₂ : G,
          z .c k j * (spatialWeightA φ z j g₁ + spatialWeightB φ z j g₂) ^ 2 *
            (star ((φ k) g₂) * star ((φ k) g₁)) =
        2 * ((Fintype.card G : ℂ) ^ 2) * (z .a k j * z .b k j * z .c k j) := fun j => by
    have hexp : ∀ g₁ g₂ : G,
        z .c k j * (spatialWeightA φ z j g₁ + spatialWeightB φ z j g₂) ^ 2 *
            (star ((φ k) g₂) * star ((φ k) g₁)) =
          (z .c k j * spatialWeightA φ z j g₁ ^ 2 * star ((φ k) g₁)) * star ((φ k) g₂) +
          (z .c k j * spatialWeightB φ z j g₂ ^ 2 * star ((φ k) g₂)) * star ((φ k) g₁) +
          2 * z .c k j *
            ((spatialWeightA φ z j g₁ * star ((φ k) g₁)) *
              (spatialWeightB φ z j g₂ * star ((φ k) g₂))) := fun g₁ g₂ => by
      ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have hA2 :
        ∑ g₁ : G, ∑ g₂ : G,
          (z .c k j * spatialWeightA φ z j g₁ ^ 2 * star ((φ k) g₁)) * star ((φ k) g₂) = 0 := by
      refine Finset.sum_eq_zero fun g₁ _ => ?_
      rw [← Finset.mul_sum, sum_star_phi_eq_ite φ k]
      simp [hk0]
    have hB2 :
        ∑ g₁ : G, ∑ g₂ : G,
          (z .c k j * spatialWeightB φ z j g₂ ^ 2 * star ((φ k) g₂)) * star ((φ k) g₁) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun g₂ _ => ?_
      rw [← Finset.mul_sum, sum_star_phi_eq_ite φ k]
      simp [hk0]
    have hAB :
        ∑ g₁ : G, ∑ g₂ : G,
          2 * z .c k j *
            ((spatialWeightA φ z j g₁ * star ((φ k) g₁)) *
              (spatialWeightB φ z j g₂ * star ((φ k) g₂))) =
          2 * ((Fintype.card G : ℂ) ^ 2) * (z .a k j * z .b k j * z .c k j) := by
      simp_rw [← Finset.mul_sum]
      rw [sum_spatialWeightB_mul_star_phi φ z j hk]
      simp_rw [← Finset.sum_mul]
      rw [sum_spatialWeightA_mul_star_phi φ z j hk]
      ring
    rw [hA2, hB2, zero_add, zero_add, hAB]
  simp_rw [hper_j, ← Finset.mul_sum]
  rw [spCross_ofRaw]

/-- Analytic evaluation of the target cross term:
$$\frac{1}{|G|^2} \sum_{g_1, g_2 \in G} \sum_{g \in G}
  \overline{\mathbf{e}_{g_1 + g_2}(g)} (P_1^\perp \mathbf{o}(g_1, g_2))(g)
  = 2 \sum_{k \neq 0} r_{kkk}(\mathbf{z}).$$ -/
theorem spatial_cross_term {G K : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup K] [Fintype K] [DecidableEq K]
    (φ : K ≃+ AddChar G ℂ) (z : WeightSpace K) :
    ((Fintype.card G : ℂ) ^ 2)⁻¹ *
      (∑ g₁ : G, ∑ g₂ : G, ∑ g : G,
        star (spatialOneHot (g₁ + g₂) g) * zeroMeanProj (netOutput φ z g₁ g₂) g) =
      2 * ∑ k ∈ Finset.univ.erase (0 : K), spCross k k k z := by
  have hd : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd2 : ((Fintype.card G : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 hd
  induction z using WeightSpace.ind with
  | ofRaw _ z =>
    simp_rw [zeroMeanProj_netOutput, star_spatialOneHot, sum_spatialOneHot_mul,
      netOutput_ofRaw, rawNetOutput_eq_sum_rawFreqOutput]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := G)) (t := Finset.univ.erase (0 : K))]
    rw [Finset.sum_congr rfl fun k hk => sum_rawFreqOutput_mul_star_phi_add φ z hk,
      ← Finset.mul_sum, ← mul_assoc]
    have hcancel : ((Fintype.card G : ℂ) ^ 2)⁻¹ * (2 * (Fintype.card G : ℂ) ^ 2) = 2 := by
      field_simp [hd2]
    rw [hcancel]

/-- Same-bank square expansion in the character basis under `z.IsZeroDC`:
$\sum_j z_{ckj}(\mathbf{w}_{aj}(g))^2 =
\sum_{m \in K} \left(\sum_{k' \in K} r_{a, k', m - k', k}(\mathbf{z})\right) \varphi_m(g)$. -/
private theorem sum_c_mul_spatialWeightA_sq {G K : Type*} [AddCommGroup G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) {z : RawWeight K q} (hDC : z.IsZeroDC) (k : K) (g : G) :
    ∑ j : Fin q, z .c k j * (spatialWeightA φ z j g) ^ 2 =
      ∑ m : K, (∑ k' : K, spSelf .a k' (m - k') k (WeightSpace.ofRaw z)) * (φ m) g := by
  have h0 : ∀ j : Fin q,
      z .c k j * (spatialWeightA φ z j g) ^ 2 =
        ∑ k₁ : K, ∑ k₂ : K,
          (z .a k₁ j * z .a k₂ j * z .c k j) * ((φ k₁) g * (φ k₂) g) := fun j => by
    rw [spatialWeightA_eq_sum_univ_of_isZeroDC φ hDC, sq,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => by ring
  simp_rw [h0]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin q)) (t := Finset.univ (α := K)),
    ← Finset.sum_mul, ← spSelf_ofRaw]
  have h2 : ∀ k₁ : K,
      ∑ k₂ : K, spSelf .a k₁ k₂ k (WeightSpace.ofRaw z) * ((φ k₁) g * (φ k₂) g) =
        ∑ m : K, spSelf .a k₁ (m - k₁) k (WeightSpace.ofRaw z) * (φ m) g := fun k₁ => by
    rw [← Equiv.sum_comp (Equiv.subRight k₁)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hphi : (φ k₁) g * (φ (m - k₁)) g = (φ m) g := by
      rw [← char_add_apply, ← map_add, add_sub_cancel]
    rw [Equiv.subRight_apply, hphi]
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul]

/-- Same-bank square expansion for bank $b$ in the character basis under `z.IsZeroDC`:
$\sum_j z_{ckj}(\mathbf{w}_{bj}(g))^2 =
\sum_{m \in K} \left(\sum_{k' \in K} r_{b, k', m - k', k}(\mathbf{z})\right) \varphi_m(g)$. -/
private theorem sum_c_mul_spatialWeightB_sq {G K : Type*} [AddCommGroup G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) {z : RawWeight K q} (hDC : z.IsZeroDC) (k : K) (g : G) :
    ∑ j : Fin q, z .c k j * (spatialWeightB φ z j g) ^ 2 =
      ∑ m : K, (∑ k' : K, spSelf .b k' (m - k') k (WeightSpace.ofRaw z)) * (φ m) g := by
  have h0 : ∀ j : Fin q,
      z .c k j * (spatialWeightB φ z j g) ^ 2 =
        ∑ k₁ : K, ∑ k₂ : K,
          (z .b k₁ j * z .b k₂ j * z .c k j) * ((φ k₁) g * (φ k₂) g) := fun j => by
    rw [spatialWeightB_eq_sum_univ_of_isZeroDC φ hDC, sq,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => by ring
  simp_rw [h0]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin q)) (t := Finset.univ (α := K)),
    ← Finset.sum_mul, ← spSelf_ofRaw]
  have h2 : ∀ k₁ : K,
      ∑ k₂ : K, spSelf .b k₁ k₂ k (WeightSpace.ofRaw z) * ((φ k₁) g * (φ k₂) g) =
        ∑ m : K, spSelf .b k₁ (m - k₁) k (WeightSpace.ofRaw z) * (φ m) g := fun k₁ => by
    rw [← Equiv.sum_comp (Equiv.subRight k₁)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hphi : (φ k₁) g * (φ (m - k₁)) g = (φ m) g := by
      rw [← char_add_apply, ← map_add, add_sub_cancel]
    rw [Equiv.subRight_apply, hphi]
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul]

/-- Cross-bank product expansion in the 2D character basis under `z.IsZeroDC`:
$\sum_j z_{ckj}(2\mathbf{w}_{aj}(g_1)\mathbf{w}_{bj}(g_2)) =
\sum_{m_1, m_2 \in K} 2 r_{m_1 m_2 k}(\mathbf{z})\varphi_{m_1}(g_1)\varphi_{m_2}(g_2)$. -/
private theorem sum_c_mul_two_spatialWeightA_mul_B {G K : Type*} [AddCommGroup G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) {z : RawWeight K q} (hDC : z.IsZeroDC) (k : K) (g₁ g₂ : G) :
    ∑ j : Fin q, z .c k j * (2 * spatialWeightA φ z j g₁ * spatialWeightB φ z j g₂) =
      ∑ m₁ : K, ∑ m₂ : K,
        (2 * spCross m₁ m₂ k (WeightSpace.ofRaw z)) * (φ m₁) g₁ * (φ m₂) g₂ := by
  have h0 : ∀ j : Fin q,
      z .c k j * (2 * spatialWeightA φ z j g₁ * spatialWeightB φ z j g₂) =
        ∑ m₁ : K, ∑ m₂ : K,
          (2 * (z .a m₁ j * z .b m₂ j * z .c k j)) * (φ m₁) g₁ * (φ m₂) g₂ := fun j => by
    rw [spatialWeightA_eq_sum_univ_of_isZeroDC φ hDC,
      spatialWeightB_eq_sum_univ_of_isZeroDC φ hDC,
      mul_assoc (2 : ℂ), Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => by ring
  simp_rw [h0]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [spCross_ofRaw, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]

/-- 2D Fourier coefficient $C_k(m_1, m_2)$ of the frequency-$k$ output component
$F_k(g_1, g_2)$ in the basis $\{\varphi_{m_1}(g_1)\varphi_{m_2}(g_2)\}_{(m_1, m_2) \in K^2}$. -/
private noncomputable def freqCoeff2D {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (w : WeightSpace K) (k m₁ m₂ : K) : ℂ :=
  (if m₂ = 0 then ∑ k' : K, spSelf .a k' (m₁ - k') k w else 0) +
  (if m₁ = 0 then ∑ k' : K, spSelf .b k' (m₂ - k') k w else 0) +
  2 * spCross m₁ m₂ k w

/-- Exact 2D character expansion of `rawFreqOutput φ z k g₁ g₂` under `z.IsZeroDC`. -/
private theorem rawFreqOutput_eq_sum_freqCoeff2D {G K : Type*} [AddCommGroup G]
    [AddCommGroup K] [Fintype K] [DecidableEq K] {q : ℕ}
    (φ : K ≃+ AddChar G ℂ) {z : RawWeight K q} (hDC : z.IsZeroDC) (k : K) (g₁ g₂ : G) :
    rawFreqOutput φ z k g₁ g₂ =
      ∑ m₁ : K, ∑ m₂ : K,
        freqCoeff2D (WeightSpace.ofRaw z) k m₁ m₂ * (φ m₁) g₁ * (φ m₂) g₂ := by
  unfold rawFreqOutput quadActivation freqCoeff2D
  have hsq : ∀ j : Fin q,
      z .c k j * (spatialWeightA φ z j g₁ + spatialWeightB φ z j g₂) ^ 2 =
        z .c k j * (spatialWeightA φ z j g₁) ^ 2 +
        z .c k j * (spatialWeightB φ z j g₂) ^ 2 +
        z .c k j * (2 * spatialWeightA φ z j g₁ * spatialWeightB φ z j g₂) := fun j => by
    ring
  simp_rw [hsq, Finset.sum_add_distrib,
    sum_c_mul_spatialWeightA_sq φ hDC k g₁,
    sum_c_mul_spatialWeightB_sq φ hDC k g₂,
    sum_c_mul_two_spatialWeightA_mul_B φ hDC k g₁ g₂,
    add_mul, Finset.sum_add_distrib]
  congr 1
  congr 1
  · symm
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_eq_single (0 : K)]
    · simp only [↓reduceIte, map_zero, char_zero_apply, mul_one]
    · intro m₂ _ hm₂
      simp [hm₂]
    · intro hnotmem
      exact False.elim (hnotmem (Finset.mem_univ 0))
  · symm
    rw [Finset.sum_eq_single (0 : K)]
    · refine Finset.sum_congr rfl fun m₂ _ => ?_
      simp only [↓reduceIte, map_zero, char_zero_apply, mul_one]
    · intro m₁ _ hm₁
      refine Finset.sum_eq_zero fun m₂ _ => ?_
      simp [hm₁]
    · intro hnotmem
      exact False.elim (hnotmem (Finset.mem_univ 0))

/-- Under `z.IsZeroDC`, the cross sum potential $r_{0, k_2, k}(\mathbf{z})$ vanishes. -/
theorem spCross_zero_left_of_isZeroDC {K : Type*} [Zero K] (k₂ k : K)
    {z : WeightSpace K} (hDC : z.IsZeroDC) :
    spCross 0 k₂ k z = 0 := by
  induction z using WeightSpace.ind with
  | ofRaw _ z =>
    have hDC' : z.IsZeroDC := hDC
    rw [spCross_ofRaw]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hDC' .a j, zero_mul, zero_mul]

/-- Under `z.IsZeroDC`, the cross sum potential $r_{k_1, 0, k}(\mathbf{z})$ vanishes. -/
theorem spCross_zero_right_of_isZeroDC {K : Type*} [Zero K] (k₁ k : K)
    {z : WeightSpace K} (hDC : z.IsZeroDC) :
    spCross k₁ 0 k z = 0 := by
  induction z using WeightSpace.ind with
  | ofRaw _ z =>
    have hDC' : z.IsZeroDC := hDC
    rw [spCross_ofRaw]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hDC' .b j, mul_zero, zero_mul]

/-- Sum of squared norms of the 2D Fourier coefficients `freqCoeff2D w k m₁ m₂` over
$(m_1, m_2) \in K \times K$ under `w.IsZeroDC`. -/
private theorem sum_norm_sq_freqCoeff2D {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    {w : WeightSpace K} (hDC : w.IsZeroDC) (k : K) :
    ∑ m₁ : K, ∑ m₂ : K, (‖freqCoeff2D w k m₁ m₂‖ : ℂ) ^ 2 =
      4 * (∑ k₁ : K, ∑ k₂ : K, (‖spCross k₁ k₂ k w‖ : ℂ) ^ 2) +
        (‖∑ k' : K, (spSelf .a k' (-k') k w + spSelf .b k' (-k') k w)‖ : ℂ) ^ 2 +
        ∑ m ∈ Finset.univ.erase (0 : K),
          ((‖∑ k' : K, spSelf .a k' (m - k') k w‖ : ℂ) ^ 2 +
            (‖∑ k' : K, spSelf .b k' (m - k') k w‖ : ℂ) ^ 2) := by
  rw [← Finset.add_sum_erase Finset.univ
    (fun m₁ => ∑ m₂ : K, (‖freqCoeff2D w k m₁ m₂‖ : ℂ) ^ 2) (Finset.mem_univ 0)]
  rw [← Finset.add_sum_erase Finset.univ
    (fun m₂ => (‖freqCoeff2D w k 0 m₂‖ : ℂ) ^ 2) (Finset.mem_univ 0)]
  have h00 :
      freqCoeff2D w k 0 0 =
        ∑ k' : K, (spSelf .a k' (-k') k w + spSelf .b k' (-k') k w) := by
    unfold freqCoeff2D
    simp [spCross_zero_left_of_isZeroDC 0 k hDC, Finset.sum_add_distrib]
  have h0m :
      ∑ m₂ ∈ Finset.univ.erase (0 : K), (‖freqCoeff2D w k 0 m₂‖ : ℂ) ^ 2 =
        ∑ m ∈ Finset.univ.erase (0 : K),
          (‖∑ k' : K, spSelf .b k' (m - k') k w‖ : ℂ) ^ 2 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    unfold freqCoeff2D
    simp [hm0, spCross_zero_left_of_isZeroDC m k hDC]
  have hm_split :
      ∑ m₁ ∈ Finset.univ.erase (0 : K), ∑ m₂ : K, (‖freqCoeff2D w k m₁ m₂‖ : ℂ) ^ 2 =
        (∑ m ∈ Finset.univ.erase (0 : K),
          (‖∑ k' : K, spSelf .a k' (m - k') k w‖ : ℂ) ^ 2) +
        4 * (∑ k₁ : K, ∑ k₂ : K, (‖spCross k₁ k₂ k w‖ : ℂ) ^ 2) := by
    have hinner : ∀ m₁ ∈ Finset.univ.erase (0 : K),
        ∑ m₂ : K, (‖freqCoeff2D w k m₁ m₂‖ : ℂ) ^ 2 =
          (‖∑ k' : K, spSelf .a k' (m₁ - k') k w‖ : ℂ) ^ 2 +
          ∑ m₂ ∈ Finset.univ.erase (0 : K),
            4 * (‖spCross m₁ m₂ k w‖ : ℂ) ^ 2 := fun m₁ hm₁ => by
      have hm₁0 : m₁ ≠ 0 := (Finset.mem_erase.mp hm₁).1
      rw [← Finset.add_sum_erase Finset.univ
        (fun m₂ => (‖freqCoeff2D w k m₁ m₂‖ : ℂ) ^ 2) (Finset.mem_univ 0)]
      congr 1
      · unfold freqCoeff2D
        simp [hm₁0, spCross_zero_right_of_isZeroDC m₁ k hDC]
      · refine Finset.sum_congr rfl fun m₂ hm₂ => ?_
        have hm₂0 : m₂ ≠ 0 := (Finset.mem_erase.mp hm₂).1
        have hval : freqCoeff2D w k m₁ m₂ = 2 * spCross m₁ m₂ k w := by
          unfold freqCoeff2D
          simp [hm₁0, hm₂0]
        rw [hval, norm_mul, Complex.norm_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    congr 1
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ
      (fun k₁ => ∑ k₂ : K, (‖spCross k₁ k₂ k w‖ : ℂ) ^ 2) (Finset.mem_univ 0)]
    have hzero_k₁ : ∑ k₂ : K, (‖spCross 0 k₂ k w‖ : ℂ) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k₂ _ => ?_
      simp [spCross_zero_left_of_isZeroDC k₂ k hDC]
    rw [hzero_k₁, zero_add]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [← Finset.add_sum_erase Finset.univ
      (fun k₂ => (‖spCross k₁ k₂ k w‖ : ℂ) ^ 2) (Finset.mem_univ 0)]
    simp [spCross_zero_right_of_isZeroDC k₁ k hDC]
  rw [h00, h0m, hm_split, Finset.sum_add_distrib (s := Finset.univ.erase (0 : K))]
  ring

/-- Analytic evaluation of the quadratic output energy term:
$$\frac{1}{|G|^2} \sum_{g_1, g_2 \in G} \sum_{g \in G} \|(P_1^\perp \mathbf{o}(g_1, g_2))(g)\|^2
  = |G| \sum_{k \neq 0} \left(4 \sum_{k_1, k_2} |r_{k_1 k_2 k}|^2
    + \Big|\sum_{p \in \{a, b\}} \sum_{k'} r_{p, k', -k', k}\Big|^2
    + \sum_{m \neq 0} \sum_{p \in \{a, b\}} \Big|\sum_{k'} r_{p, k', m - k', k}\Big|^2\right).$$ -/
theorem spatial_output_energy {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] [DecidableEq K]
    (φ : K ≃+ AddChar G ℂ) {z : WeightSpace K} (hDC : z.IsZeroDC) :
    ((Fintype.card G : ℂ) ^ 2)⁻¹ *
      (∑ g₁ : G, ∑ g₂ : G, ∑ g : G,
        (‖zeroMeanProj (netOutput φ z g₁ g₂) g‖ : ℂ) ^ 2) =
      (Fintype.card G : ℂ) *
        ∑ k ∈ Finset.univ.erase (0 : K),
          (4 * (∑ k₁ : K, ∑ k₂ : K, (‖spCross k₁ k₂ k z‖ : ℂ) ^ 2) +
            (‖∑ k' : K, (spSelf .a k' (-k') k z + spSelf .b k' (-k') k z)‖ : ℂ) ^ 2 +
            ∑ m ∈ Finset.univ.erase (0 : K),
              ((‖∑ k' : K, spSelf .a k' (m - k') k z‖ : ℂ) ^ 2 +
                (‖∑ k' : K, spSelf .b k' (m - k') k z‖ : ℂ) ^ 2)) := by
  have hd : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd2 : ((Fintype.card G : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 hd
  induction z using WeightSpace.ind with
  | ofRaw _ z =>
    have hDC' : z.IsZeroDC := hDC
    simp_rw [zeroMeanProj_netOutput, netOutput_ofRaw, rawNetOutput_eq_sum_rawFreqOutput,
      sum_norm_sq_star_char_comb φ (Finset.univ.erase (0 : K)), ← Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := G)) (t := Finset.univ.erase (0 : K)),
      rawFreqOutput_eq_sum_freqCoeff2D φ hDC',
      sum_norm_sq_char_comb_2d φ (freqCoeff2D (WeightSpace.ofRaw z) _),
      sum_norm_sq_freqCoeff2D hDC, ← Finset.mul_sum]
    have hcancel :
        ((Fintype.card G : ℂ) ^ 2)⁻¹ *
          (Fintype.card G : ℂ) * ((Fintype.card G : ℂ) ^ 2) =
        (Fintype.card G : ℂ) := by
      field_simp [hd2]
    rw [← mul_assoc, ← mul_assoc, hcancel]

/-- Average projected one-hot target norm over $(g_1, g_2) \in G \times G$:
$$\frac{1}{|G|^2} \sum_{g_1, g_2 \in G} \sum_{g \in G} \|(P_1^\perp \mathbf{e}_{g_1 + g_2})(g)\|^2
  = \frac{|G| - 1}{|G|}.$$ -/
theorem spatial_target_norm_avg (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    ((Fintype.card G : ℝ) ^ 2)⁻¹ *
      (∑ g₁ : G, ∑ g₂ : G, ∑ g : G,
        ‖zeroMeanProj (spatialOneHot (g₁ + g₂)) g‖ ^ 2) =
      ((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ) := by
  have hd : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [sum_spatialOneHot_zeroMeanProj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hd]

/-- Complex-cast version of `spatial_target_norm_avg`. -/
theorem spatial_target_norm_avg_complex (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    ((Fintype.card G : ℂ) ^ 2)⁻¹ *
      (∑ g₁ : G, ∑ g₂ : G, ∑ g : G,
        (‖zeroMeanProj (spatialOneHot (g₁ + g₂)) g‖ : ℂ) ^ 2) =
      ((Fintype.card G : ℂ) - 1) / (Fintype.card G : ℂ) := by
  have hd : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [sum_spatialOneHot_zeroMeanProj_complex, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp [hd]

private theorem norm_sq_real_linear_sub {c a b : ℂ}
    (hc : star c = c) (ha : star a = a) (hb : star b = b) :
    (‖c * a - b‖ : ℂ) ^ 2 =
      c ^ 2 * (‖a‖ : ℂ) ^ 2 - (2 * c) * (star b * a) + (‖b‖ : ℂ) ^ 2 := by
  simp_rw [ofReal_norm_sq_eq_star_mul, star_sub, star_mul, hc, ha, hb]
  ring

/-- **Analytic form of the $L_2$ loss with quadratic activation**:
For any Hermitian, zero-DC Fourier weight $\mathbf{z} \in \mathcal{Z}$, the spatial projected $L_2$
loss $\ell$ equals the decoupled spectral loss
$\ell(\mathbf{z}) = d^{-1} \sum_{k \neq 0} \ell_k(\mathbf{z}) + (d - 1)/d$. -/
theorem spatialLoss_eq_spectralLoss {G K : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup K] [Fintype K] [DecidableEq K]
    (φ : K ≃+ AddChar G ℂ) {z : WeightSpace K}
    (hHerm : z.IsHermitian) (hDC : z.IsZeroDC) :
    (spatialLoss φ z : ℂ) = spectralLoss z := by
  have hcard : Fintype.card K = Fintype.card G := card_eq_of_addEquiv_addChar φ
  have hd : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold spatialLoss
  push_cast
  have hproj : ∀ g₁ g₂ g : G,
      zeroMeanProj
        (fun g' => ((2 * (Fintype.card G : ℂ))⁻¹) * netOutput φ z g₁ g₂ g' -
          spatialOneHot (g₁ + g₂) g') g =
      ((2 * (Fintype.card G : ℂ))⁻¹) * zeroMeanProj (netOutput φ z g₁ g₂) g -
        zeroMeanProj (spatialOneHot (g₁ + g₂)) g := fun g₁ g₂ g => by
    exact (congrFun (zeroMeanProj_sub
      (fun g' => ((2 * (Fintype.card G : ℂ))⁻¹) * netOutput φ z g₁ g₂ g')
      (spatialOneHot (g₁ + g₂))) g).trans
      (congrArg (· - zeroMeanProj (spatialOneHot (g₁ + g₂)) g)
        (congrFun (zeroMeanProj_smul ((2 * (Fintype.card G : ℂ))⁻¹)
          (netOutput φ z g₁ g₂)) g))
  have hc_star : star ((2 * (Fintype.card G : ℂ))⁻¹) = (2 * (Fintype.card G : ℂ))⁻¹ := by
    simp
  have hterm : ∀ g₁ g₂ g : G,
      (‖zeroMeanProj
        (fun g' => ((2 * (Fintype.card G : ℂ))⁻¹) * netOutput φ z g₁ g₂ g' -
          spatialOneHot (g₁ + g₂) g') g‖ : ℂ) ^ 2 =
      (((2 * (Fintype.card G : ℂ))⁻¹) ^ 2) *
          (‖zeroMeanProj (netOutput φ z g₁ g₂) g‖ : ℂ) ^ 2 -
        (2 * ((2 * (Fintype.card G : ℂ))⁻¹)) *
          (star (zeroMeanProj (spatialOneHot (g₁ + g₂)) g) *
            zeroMeanProj (netOutput φ z g₁ g₂) g) +
        (‖zeroMeanProj (spatialOneHot (g₁ + g₂)) g‖ : ℂ) ^ 2 := fun g₁ g₂ g => by
    rw [hproj g₁ g₂ g]
    refine norm_sq_real_linear_sub hc_star ?_ ?_
    · rw [zeroMeanProj_netOutput]
      exact star_netOutput_of_isHermitian φ hHerm g₁ g₂ g
    · exact star_zeroMeanProj_of_star_eq (star_spatialOneHot (g₁ + g₂)) g
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_star_zeroMeanProj_mul (spatialOneHot _) (netOutput φ z _ _)]
  have hsplit :
      ((Fintype.card G : ℂ) ^ 2)⁻¹ *
        ((((2 * (Fintype.card G : ℂ))⁻¹) ^ 2) *
            (∑ x : G, ∑ x_1 : G, ∑ x_2 : G,
              (‖zeroMeanProj (netOutput φ z x x_1) x_2‖ : ℂ) ^ 2) -
          (2 * ((2 * (Fintype.card G : ℂ))⁻¹)) *
            (∑ x : G, ∑ x_1 : G, ∑ x_2 : G,
              star (spatialOneHot (x + x_1) x_2) *
                zeroMeanProj (netOutput φ z x x_1) x_2) +
          ∑ x : G, ∑ x_1 : G, ∑ x_2 : G,
            (‖zeroMeanProj (spatialOneHot (x + x_1)) x_2‖ : ℂ) ^ 2) =
      (((2 * (Fintype.card G : ℂ))⁻¹) ^ 2) *
          (((Fintype.card G : ℂ) ^ 2)⁻¹ *
            (∑ x : G, ∑ x_1 : G, ∑ x_2 : G,
              (‖zeroMeanProj (netOutput φ z x x_1) x_2‖ : ℂ) ^ 2)) -
        (2 * ((2 * (Fintype.card G : ℂ))⁻¹)) *
          (((Fintype.card G : ℂ) ^ 2)⁻¹ *
            (∑ x : G, ∑ x_1 : G, ∑ x_2 : G,
              star (spatialOneHot (x + x_1) x_2) *
                zeroMeanProj (netOutput φ z x x_1) x_2)) +
        ((Fintype.card G : ℂ) ^ 2)⁻¹ *
          (∑ x : G, ∑ x_1 : G, ∑ x_2 : G,
            (‖zeroMeanProj (spatialOneHot (x + x_1)) x_2‖ : ℂ) ^ 2) := by
    ring
  rw [hsplit, spatial_output_energy φ hDC, spatial_cross_term φ z,
    spatial_target_norm_avg_complex G]
  change _ =
    ((Fintype.card K : ℂ)⁻¹) *
      (∑ k ∈ Finset.univ.erase (0 : K),
        (-2 * spCross k k k z +
          (∑ k₁ : K, ∑ k₂ : K, (‖spCross k₁ k₂ k z‖ : ℂ) ^ 2) +
          (1 / 4 : ℂ) *
            (‖∑ k' : K, (spSelf .a k' (-k') k z + spSelf .b k' (-k') k z)‖ : ℂ) ^ 2 +
          (1 / 4 : ℂ) * ∑ m ∈ Finset.univ.erase (0 : K),
            ((‖∑ k' : K, spSelf .a k' (m - k') k z‖ : ℂ) ^ 2 +
              (‖∑ k' : K, spSelf .b k' (m - k') k z‖ : ℂ) ^ 2))) +
      ((Fintype.card K : ℂ) - 1) / (Fintype.card K : ℂ)
  rw [hcard]
  have hcancel4 :
      (((2 * (Fintype.card G : ℂ))⁻¹) ^ 2) * (Fintype.card G : ℂ) =
        (Fintype.card G : ℂ)⁻¹ * (1 / 4 : ℂ) := by
    field_simp [hd]
    ring
  have hcancel2 :
      2 * ((2 * (Fintype.card G : ℂ))⁻¹) = (Fintype.card G : ℂ)⁻¹ := by
    field_simp [hd]
  rw [← mul_assoc (((2 * (Fintype.card G : ℂ))⁻¹) ^ 2), hcancel4, hcancel2]
  congr 1
  rw [mul_assoc ((Fintype.card G : ℂ)⁻¹), ← mul_sub ((Fintype.card G : ℂ)⁻¹)]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Real-valued equivalence between the spatial projected $L_2$ loss and the real spectral loss
$\mathrm{Re}\ \ell(\mathbf{z})$ for any Hermitian, zero-DC weight $\mathbf{z} \in \mathcal{Z}$. -/
theorem spatialLoss_eq_spectralLossReal {G K : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup K] [Fintype K] [DecidableEq K]
    (φ : K ≃+ AddChar G ℂ) {z : WeightSpace K}
    (hHerm : z.IsHermitian) (hDC : z.IsZeroDC) :
    spatialLoss φ z = spectralLossReal z := by
  have h := congrArg Complex.re (spatialLoss_eq_spectralLoss φ hHerm hDC)
  exact Complex.ofReal_re (spatialLoss φ z) ▸ h

/-- Specialization of `spatialLoss_eq_spectralLoss` to the canonical self-indexed case
$K = \hat{G} = \mathrm{AddChar}\ G\ \mathbb{C}$ with $\varphi = \mathrm{id}_{\hat{G}}$. -/
theorem spatialLoss_eq_spectralLoss_self {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [DecidableEq (AddChar G ℂ)] {z : WeightSpace (AddChar G ℂ)}
    (hHerm : z.IsHermitian) (hDC : z.IsZeroDC) :
    (spatialLoss (AddEquiv.refl (AddChar G ℂ)) z : ℂ) = spectralLoss z :=
  spatialLoss_eq_spectralLoss (AddEquiv.refl (AddChar G ℂ)) hHerm hDC

/-- Any Hermitian, zero-DC weight $\mathbf{z} \in \mathcal{Z}$ satisfying the sufficient $0/1$-set
condition `SatisfiesSufficientGlobalCond z` achieves zero spatial projected $L_2$ loss:
$\ell = 0$. -/
theorem spatialLoss_eq_zero_of_sufficient {G K : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup K] [Fintype K] [DecidableEq K]
    (φ : K ≃+ AddChar G ℂ) {z : WeightSpace K}
    (hHerm : z.IsHermitian) (hDC : z.IsZeroDC) (hSuff : SatisfiesSufficientGlobalCond z) :
    spatialLoss φ z = 0 := by
  rw [spatialLoss_eq_spectralLossReal φ hHerm hDC,
    spectralLossReal_eq_zero_of_sufficient hSuff]

end Papers.arxiv_2410_01779

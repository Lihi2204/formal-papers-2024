module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krumnow, Zoltán Zimborás, Jens
   Eisert, "Extendibility of fermionic states and rigorous ground state approximations of
   interacting fermionic systems", arXiv:2410.08322 (v1), https://arxiv.org/abs/2410.08322.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08322.FermionicAlgebra
public import Papers.arxiv_2410_08322.FermionicTwoSite
public import Papers.arxiv_2410_08322.QuantumDefs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Monogamy of Fermionic Two-Site Correlations

Formalizes the monogamy bounds for anti-symmetric fermionic two-site correlations from
Krumnow–Zimborás–Eisert, `arXiv:2410.08322v1`: operator norms of linear combinations and bipartite
products of odd Majorana monomials, site-level and edge-averaged monogamy bounds (including vertex
covers, regular graphs, and star graphs), complete-bipartite correlation suppression, and the
`p = 1` optimality-witness state saturating the `1 / √(|V₁||V₂|)` and `1 / √(N - 1)` scaling.
All results are proved under standard Lean axioms.
-/

@[expose] public section
noncomputable section
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator
namespace Papers.arxiv_2410_08322

/-! ### Section 1: Norm of Linear Combinations of Odd Fermionic Operators -/
section OddOperatorNorms
private lemma l2_opNorm_eq_sqrt_of_mul_self {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℂ} {r : ℝ} (hr : 0 ≤ r) (hsq : Mᴴ * M = (r : ℂ) • 1) : ‖M‖ = Real.sqrt r := by
  have hc := CStarRing.norm_star_mul_self (x := M)
  rw [Matrix.star_eq_conjTranspose, hsq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr,
    l2_opNorm_of_unitary (by simp : (1 : Matrix n n ℂ)ᴴ * 1 = 1), mul_one] at hc
  rw [← Real.sqrt_sq (norm_nonneg M), sq, ← hc]
private lemma conjTranspose_mul_sum_of_anticomm {n ι : Type*} [Fintype n] [DecidableEq n]
    (S : Finset ι) (c : ι → ℂ) (m : ι → Matrix n n ℂ)
    (hunit : ∀ j ∈ S, (m j)ᴴ * m j = 1)
    (hanti : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → (m j)ᴴ * m k + (m k)ᴴ * m j = 0)
    (hphase : ∀ j ∈ S, ∀ k ∈ S, star (c j) * c k = star (c k) * c j) :
    (∑ j ∈ S, c j • m j)ᴴ * (∑ j ∈ S, c j • m j) =
      ((∑ j ∈ S, ‖c j‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  classical
  let f : ι → ι → Matrix n n ℂ := fun j k ↦ (star (c j) * c k) • ((m j)ᴴ * m k)
  let O : Matrix n n ℂ := ∑ j ∈ S, ∑ k ∈ S, if j = k then 0 else f j k
  have hexp : (∑ j ∈ S, c j • m j)ᴴ * (∑ j ∈ S, c j • m j) = (∑ j ∈ S, f j j) + O := by
    rw [Matrix.conjTranspose_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Matrix.conjTranspose_smul, Finset.mul_sum,
      show f j j = ∑ k ∈ S, if j = k then f j k else 0 by simp [hj], ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; split_ifs <;> simp [f]
  have hO2 : O + O = 0 := by
    conv_rhs => rw [← Finset.sum_const_zero (s := S)]
    dsimp only [O]; conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun k hk ↦ ?_
      by_cases hjk : j = k
      · simp [hjk]
      · simp only [hjk, Ne.symm hjk, ite_false, f, ← hphase k hk j hj, ← smul_add,
          hanti j hj k hk hjk, smul_zero]
  have hO : O = 0 :=
    (smul_eq_zero.mp (by rw [two_smul]; exact hO2 : (2 : ℂ) • O = 0)).resolve_left two_ne_zero
  rw [hexp, hO, add_zero, show ∑ j ∈ S, f j j = ∑ j ∈ S, ((‖c j‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)
    from Finset.sum_congr rfl fun j hj ↦ by
      simp only [f, hunit j hj]; congr 1; rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl,
    ← Finset.sum_smul, Complex.ofReal_sum]

private lemma bipartite_conjTranspose_mul_self {n ι : Type*} [Fintype n] [DecidableEq n]
    (V₁ V₂ : Finset ι) (m₁ m₂ : ι → Matrix n n ℂ)
    (h1u : ∀ j ∈ V₁, (m₁ j)ᴴ * m₁ j = 1) (h2u : ∀ k ∈ V₂, (m₂ k)ᴴ * m₂ k = 1)
    (h1a : ∀ j ∈ V₁, ∀ k ∈ V₁, j ≠ k → (m₁ j)ᴴ * m₁ k + (m₁ k)ᴴ * m₁ j = 0)
    (h2a : ∀ j ∈ V₂, ∀ k ∈ V₂, j ≠ k → (m₂ j)ᴴ * m₂ k + (m₂ k)ᴴ * m₂ j = 0) :
    (∑ j ∈ V₁, ∑ k ∈ V₂, m₁ j * m₂ k)ᴴ * (∑ j ∈ V₁, ∑ k ∈ V₂, m₁ j * m₂ k) =
      (((V₁.card : ℝ) * (V₂.card : ℝ) : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  let O₁ : Matrix n n ℂ := ∑ j ∈ V₁, m₁ j; let O₂ : Matrix n n ℂ := ∑ k ∈ V₂, m₂ k
  have hfac : ∑ j ∈ V₁, ∑ k ∈ V₂, m₁ j * m₂ k = O₁ * O₂ := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
  have hO₁ : O₁ᴴ * O₁ = ((V₁.card : ℝ) : ℂ) • 1 := by
    simpa [O₁] using conjTranspose_mul_sum_of_anticomm V₁ (fun _ ↦ 1) m₁ h1u h1a (fun _ _ _ _ ↦ rfl)
  have hO₂ : O₂ᴴ * O₂ = ((V₂.card : ℝ) : ℂ) • 1 := by
    simpa [O₂] using conjTranspose_mul_sum_of_anticomm V₂ (fun _ ↦ 1) m₂ h2u h2a (fun _ _ _ _ ↦ rfl)
  rw [hfac, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc O₁ᴴ, hO₁,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hO₂, smul_smul, Complex.ofReal_mul]

variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}

private lemma siteMonomial_conjTranspose_anticomm {j k : V} (hjk : j ≠ k)
    {J : Finset (Fin (2 * p))} (hJ : Odd J.card) :
    (siteMonomial (V := V) (p := p) j J)ᴴ * siteMonomial k J +
      (siteMonomial k J)ᴴ * siteMonomial j J = 0 := by
  rw [siteMonomial_conjTranspose, siteMonomial_conjTranspose, Matrix.smul_mul, Matrix.smul_mul,
    siteMonomial_comm_or_anticomm hjk J J, (hJ.mul hJ).neg_one_pow, neg_one_smul, smul_neg,
    neg_add_cancel]

/-- Constant-phase complex linear combinations of odd single-site Majorana monomials have
operator norm equal to the Euclidean norm of the coefficient vector. -/
theorem l2_opNorm_sum_constPhase_siteMonomial (V₁ : Finset V) (J : Finset (Fin (2 * p)))
    (hJ : Odd J.card) (c : V → ℂ)
    (hphase : ∀ j ∈ V₁, ∀ k ∈ V₁, star (c j) * c k = star (c k) * c j) :
    ‖∑ j ∈ V₁, c j • siteMonomial (V := V) (p := p) j J‖ = Real.sqrt (∑ j ∈ V₁, ‖c j‖ ^ 2) :=
  l2_opNorm_eq_sqrt_of_mul_self (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (conjTranspose_mul_sum_of_anticomm V₁ c (fun j ↦ siteMonomial j J)
      (fun j _ ↦ siteMonomial_conjTranspose_mul_self j J)
      (fun _ _ _ _ hjk ↦ siteMonomial_conjTranspose_anticomm hjk hJ) hphase)

/-- Real linear combinations of odd single-site Majorana monomials have operator norm equal to
the Euclidean norm of the real weights. -/
theorem l2_opNorm_sum_real_siteMonomial (V₁ : Finset V) (J : Finset (Fin (2 * p)))
    (hJ : Odd J.card) (c : V → ℝ) :
    ‖∑ j ∈ V₁, (c j : ℂ) • siteMonomial (V := V) (p := p) j J‖ = Real.sqrt (∑ j ∈ V₁, c j ^ 2) := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    l2_opNorm_sum_constPhase_siteMonomial (V := V) (p := p) V₁ J hJ (fun j ↦ (c j : ℂ))
      (fun _ _ _ _ ↦ by simp [mul_comm])

/-- Bipartite sums of products of odd single-site Majorana monomials have operator norm
`√(|V₁| |V₂|)` (valid for arbitrary finite subsets `V₁, V₂`). -/
theorem l2_opNorm_sum_bipartite_siteMonomial (V₁ V₂ : Finset V)
    (J K : Finset (Fin (2 * p))) (hJ : Odd J.card) (hK : Odd K.card) :
    ‖∑ j ∈ V₁, ∑ k ∈ V₂,
      siteMonomial (V := V) (p := p) j J * siteMonomial (V := V) (p := p) k K‖ =
      Real.sqrt ((V₁.card : ℝ) * (V₂.card : ℝ)) :=
  l2_opNorm_eq_sqrt_of_mul_self (by positivity)
    (bipartite_conjTranspose_mul_self V₁ V₂ (fun j ↦ siteMonomial j J) (fun k ↦ siteMonomial k K)
      (fun j _ ↦ siteMonomial_conjTranspose_mul_self j J)
      (fun k _ ↦ siteMonomial_conjTranspose_mul_self k K)
      (fun _ _ _ _ hjk ↦ siteMonomial_conjTranspose_anticomm hjk hJ)
      (fun _ _ _ _ hjk ↦ siteMonomial_conjTranspose_anticomm hjk hK))

end OddOperatorNorms

/-! ### Section 2: Majorana-Product Helpers and Two-Site Algebra Bridge -/

section MajoranaHelpers
private lemma eq_of_trace_mul_eq {n : Type*} [Fintype n] {X Y : Matrix n n ℂ}
    (h : ∀ A : Matrix n n ℂ, (X * A).trace = (Y * A).trace) : X = Y := by
  classical
  ext a b
  have htr : ∀ M : Matrix n n ℂ, (M * Matrix.single b a (1 : ℂ)).trace = M a b := fun M ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single a (fun _ _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx.symm])
      (fun hm ↦ absurd (Finset.mem_univ a) hm),
      Finset.sum_eq_single b (fun _ _ hy ↦ by simp [hy.symm])
      (fun hm ↦ absurd (Finset.mem_univ b) hm)]; simp
  simpa [htr] using h (Matrix.single b a (1 : ℂ))
private lemma majoranaCoeff_eq_trace {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (A : Matrix (FockConfig V p) (FockConfig V p) ℂ) (I : Finset (V × Fin (2 * p))) :
    majoranaCoeff A I = ((2 ^ (p * Fintype.card V) : ℂ)⁻¹) * ((majoranaMonomial I)ᴴ * A).trace := by
  have htr : ((majoranaMonomial I)ᴴ * A).trace =
      majoranaCoeff A I * (2 ^ (p * Fintype.card V) : ℂ) := by
    conv_lhs => rw [eq_sum_majoranaCoeff_smul_majoranaMonomial A]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      trace_conjTranspose_majoranaMonomial_mul]
    rw [Finset.sum_eq_single I (fun _ _ h ↦ by simp [h.symm])
      (fun hm ↦ absurd (Finset.mem_univ I) hm)]; simp
  have hD : (2 ^ (p * Fintype.card V) : ℂ) ≠ 0 := by positivity
  rw [htr]; field_simp [hD]
private lemma majoranaMonomial_eq_smul_conjTranspose {V : Type*} [Fintype V] [LinearOrder V]
    {p : ℕ} (I : Finset (V × Fin (2 * p))) :
    majoranaMonomial (V := V) (p := p) I =
      ((-1 : ℂ) ^ (I.card * (I.card - 1) / 2)) • (majoranaMonomial I)ᴴ := by
  rw [majoranaMonomial_conjTranspose, smul_smul, ← mul_pow]; norm_num

/-- For a Hermitian operator `A`, complex conjugation multiplies each Majorana coefficient
`majoranaCoeff A I` by the cardinality-dependent sign `(-1)^(|I|(|I|-1)/2)`. -/
theorem star_majoranaCoeff_of_isHermitian {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    {A : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hA : A.IsHermitian)
    (I : Finset (V × Fin (2 * p))) :
    star (majoranaCoeff A I) = ((-1 : ℂ) ^ (I.card * (I.card - 1) / 2)) * majoranaCoeff A I := by
  rw [majoranaCoeff_eq_trace, star_mul', star_inv₀, star_pow, star_ofNat,
    ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hA.eq, Matrix.trace_mul_comm A]
  conv_lhs => rw [majoranaMonomial_eq_smul_conjTranspose I]
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring

private lemma majoranaOp_mul_majoranaProd' {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (a : V × Fin (2 * p)) : ∀ l : List (V × Fin (2 * p)), a ∉ l →
      majoranaOp a.1 a.2 * majoranaProd l =
        ((-1 : ℂ) ^ l.length) • (majoranaProd l * majoranaOp a.1 a.2)
  | [], _ => by simp [majoranaProd_nil]
  | b :: l, hnot => by
    have hab : (a.1, a.2) ≠ (b.1, b.2) := fun h ↦ hnot (by cases a; cases b; simp at h; simp [h])
    rw [majoranaProd_cons, List.length_cons, pow_succ, ← Matrix.mul_assoc,
      eq_neg_of_add_eq_zero_left (majoranaOp_anticommute hab), Matrix.neg_mul, Matrix.mul_assoc,
      majoranaOp_mul_majoranaProd' a l fun h ↦ hnot (List.mem_cons_of_mem _ h),
      Matrix.mul_smul, ← neg_smul, neg_eq_neg_one_mul, mul_comm (-1 : ℂ), Matrix.mul_assoc]
private lemma majoranaProd_mul_comm_of_disjoint' {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ} :
    ∀ l₁ l₂ : List (V × Fin (2 * p)), (∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b) →
      majoranaProd l₁ * majoranaProd l₂ =
        ((-1 : ℂ) ^ (l₁.length * l₂.length)) • (majoranaProd l₂ * majoranaProd l₁)
  | [], _, _ => by simp [majoranaProd_nil]
  | a :: l₁, l₂, hdisj => by
    have ha : a ∉ l₂ := fun hm ↦ hdisj a List.mem_cons_self a hm rfl
    rw [majoranaProd_cons,
      show (a :: l₁).length * l₂.length = l₁.length * l₂.length + l₂.length by simp [Nat.add_mul],
      Matrix.mul_assoc,
      majoranaProd_mul_comm_of_disjoint' l₁ l₂ fun x hx ↦ hdisj x (List.mem_cons_of_mem _ hx),
      Matrix.mul_smul, ← Matrix.mul_assoc, majoranaOp_mul_majoranaProd' a l₂ ha, Matrix.smul_mul,
      smul_smul, ← pow_add, Matrix.mul_assoc]
private lemma lexList_image_site {V : Type*} [LinearOrder V] {p : ℕ}
    (j : V) (J : Finset (Fin (2 * p))) :
    lexList (J.image (j, ·)) = (J.sort (· ≤ ·)).map (j, ·) :=
  ((List.perm_ext_iff_of_nodup (nodup_lexList _)
    ((J.sort_nodup (· ≤ ·)).map fun _ _ h ↦ (Prod.mk.inj h).2)).mpr
      fun _ ↦ by simp [mem_lexList]).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ toLex.injective (le_antisymm h1 h2)) (pairwise_lexList _)
    ((J.pairwise_sort (· ≤ ·)).map (j, ·) fun _ _ h ↦ Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, h⟩))
private lemma lexList_pair_union_of_lt {V : Type*} [LinearOrder V] {p : ℕ}
    {j k : V} (hjk : j < k) (J L : Finset (Fin (2 * p))) :
    lexList (J.image (j, ·) ∪ L.image (k, ·)) =
      (J.sort (· ≤ ·)).map (j, ·) ++ (L.sort (· ≤ ·)).map (k, ·) := by
  refine ((List.perm_ext_iff_of_nodup (nodup_lexList _) (List.nodup_append.mpr
    ⟨(J.sort_nodup (· ≤ ·)).map fun _ _ h ↦ (Prod.mk.inj h).2,
     (L.sort_nodup (· ≤ ·)).map fun _ _ h ↦ (Prod.mk.inj h).2, fun a ha b hb hab ↦ by
      subst hab; rw [List.mem_map] at ha hb; rcases ha with ⟨_, _, rfl⟩
      rcases hb with ⟨_, _, h⟩; exact hjk.ne (Prod.mk.inj h).1.symm⟩)).mpr fun _ ↦ by
    simp [mem_lexList]).eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ toLex.injective (le_antisymm h1 h2))
    (pairwise_lexList _) (List.pairwise_append.mpr
      ⟨(J.pairwise_sort (· ≤ ·)).map (j, ·) fun _ _ h ↦ Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, h⟩),
       (L.pairwise_sort (· ≤ ·)).map (k, ·) fun _ _ h ↦ Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, h⟩),
       fun a ha b hb ↦ by
        rw [List.mem_map] at ha hb; rcases ha with ⟨_, _, rfl⟩; rcases hb with ⟨_, _, rfl⟩
        exact Prod.Lex.le_iff.mpr (Or.inl hjk)⟩)
private lemma siteImg_comm_or_anticomm {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    {j k : V} (hjk : j ≠ k) (J K : Finset (Fin (2 * p))) :
    majoranaMonomial (V := V) (p := p) (J.image (j, ·)) * majoranaMonomial (K.image (k, ·)) =
      ((-1 : ℂ) ^ (J.card * K.card)) •
        (majoranaMonomial (K.image (k, ·)) * majoranaMonomial (J.image (j, ·))) := by
  have hdisj : ∀ a ∈ lexList (J.image (j, ·)), ∀ b ∈ lexList (K.image (k, ·)), a ≠ b := by
    rintro a ha b hb rfl; rw [mem_lexList, Finset.mem_image] at ha hb
    rcases ha with ⟨_, _, rfl⟩; rcases hb with ⟨_, _, h⟩; exact hjk (Prod.mk.inj h).1.symm
  rw [majoranaMonomial_eq, majoranaMonomial_eq, majoranaProd_mul_comm_of_disjoint' _ _ hdisj,
    length_lexList, length_lexList,
    Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2,
    Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
private lemma siteImg_conjTranspose_anticomm {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    {j k : V} (hjk : j ≠ k) {J : Finset (Fin (2 * p))} (hJ : Odd J.card) :
    (majoranaMonomial (V := V) (p := p) (J.image (j, ·)))ᴴ * majoranaMonomial (J.image (k, ·)) +
      (majoranaMonomial (J.image (k, ·)))ᴴ * majoranaMonomial (J.image (j, ·)) = 0 := by
  have hc : ∀ u : V, (J.image (u, ·)).card = J.card := fun _ ↦
    Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
  rw [majoranaMonomial_conjTranspose, majoranaMonomial_conjTranspose, hc, hc, Matrix.smul_mul,
    Matrix.smul_mul, siteImg_comm_or_anticomm hjk J J, (hJ.mul hJ).neg_one_pow, neg_one_smul,
    smul_neg, neg_add_cancel]
private lemma siteImg_mul_eq_smul_union {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    {j k : V} (hjk : j ≠ k) (J L : Finset (Fin (2 * p))) :
    majoranaMonomial (V := V) (p := p) (J.image (j, ·)) * majoranaMonomial (L.image (k, ·)) =
      (if j < k then (1 : ℂ) else (-1 : ℂ) ^ (J.card * L.card)) •
        majoranaMonomial (J.image (j, ·) ∪ L.image (k, ·)) := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · simp only [hlt, ite_true, one_smul, majoranaMonomial_eq, lexList_image_site,
      lexList_pair_union_of_lt hlt J L, majoranaProd_append]
  · simp only [not_lt.mpr hgt.le, ite_false]
    rw [siteImg_comm_or_anticomm hjk J L, Finset.union_comm]; congr 1
    simp only [majoranaMonomial_eq, lexList_image_site, lexList_pair_union_of_lt hgt L J,
      majoranaProd_append]
private lemma fin_two_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide
private def pairFinsetEquiv (p : ℕ) :
    Finset (Fin (2 * p)) × Finset (Fin (2 * p)) ≃ Finset (Fin 2 × Fin (2 * p)) where
  toFun JL := JL.1.image (0, ·) ∪ JL.2.image (1, ·)
  invFun I := ((I.filter (·.1 = 0)).image Prod.snd, (I.filter (·.1 = 1)).image Prod.snd)
  left_inv JL := by rcases JL with ⟨J, L⟩; ext γ <;> simp
  right_inv I := by ext ⟨t, γ⟩; fin_cases t <;> simp
private lemma pairFinsetEquiv_filter_card (p : ℕ) (t : Fin 2) (J L : Finset (Fin (2 * p))) :
    ((pairFinsetEquiv p (J, L)).filter (·.1 = t)).card = if t = 0 then J.card else L.card := by
  fin_cases t
  · change ((pairFinsetEquiv p (J, L)).filter (·.1 = 0)).card = J.card
    rw [show (pairFinsetEquiv p (J, L)).filter (·.1 = 0) = J.image (0, ·) by
      ext ⟨s, γ⟩; fin_cases s <;> simp [pairFinsetEquiv],
      Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
  · change ((pairFinsetEquiv p (J, L)).filter (·.1 = 1)).card = L.card
    rw [show (pairFinsetEquiv p (J, L)).filter (·.1 = 1) = L.image (1, ·) by
      ext ⟨s, γ⟩; fin_cases s <;> simp [pairFinsetEquiv],
      Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
private lemma majoranaMonomial_pairFinsetEquiv (p : ℕ) (J L : Finset (Fin (2 * p))) :
    majoranaMonomial (V := Fin 2) (p := p) (pairFinsetEquiv p (J, L)) =
      majoranaMonomial (J.image (0, ·)) * majoranaMonomial (L.image (1, ·)) := by
  have h := siteImg_mul_eq_smul_union (V := Fin 2) (p := p) fin_two_zero_ne_one J L
  rw [ite_eq_left_iff.mpr fun hc ↦ absurd (by decide : (0 : Fin 2) < 1) hc, one_smul] at h
  exact h.symm
private lemma eq_of_trace_mul_pairMonomial {p : ℕ}
    {X Y : Matrix (FockConfig (Fin 2) p) (FockConfig (Fin 2) p) ℂ}
    (h : ∀ J L : Finset (Fin (2 * p)),
      (X * majoranaMonomial (pairFinsetEquiv p (J, L))).trace =
      (Y * majoranaMonomial (pairFinsetEquiv p (J, L))).trace) : X = Y :=
  eq_of_trace_mul_eq fun A ↦ by
    conv_lhs => rw [eq_sum_majoranaCoeff_smul_majoranaMonomial A]
    conv_rhs => rw [eq_sum_majoranaCoeff_smul_majoranaMonomial A]
    rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum,
      ← Equiv.sum_comp (pairFinsetEquiv p), ← Equiv.sum_comp (pairFinsetEquiv p),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun L _ ↦ by
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, h J L]
private lemma fermionicTwoSiteRdm_sub {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (X Y : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i j : V) (hij : i ≠ j) :
    fermionicTwoSiteRdm (X - Y) i j hij =
      fermionicTwoSiteRdm X i j hij - fermionicTwoSiteRdm Y i j hij :=
  eq_of_trace_mul_eq fun A ↦ by
    rw [trace_fermionicTwoSiteRdm_mul, Matrix.sub_mul, Matrix.trace_sub,
      ← trace_fermionicTwoSiteRdm_mul, ← trace_fermionicTwoSiteRdm_mul,
      Matrix.sub_mul, Matrix.trace_sub]
private lemma card_siteConfig (p : ℕ) : Fintype.card (SiteConfig p) = 2 ^ p := by
  have h : Fintype.card (Fin p → Bool) = 2 ^ p := by simp
  exact h
private def twoSiteLiftFin2 (p : ℕ) :
    Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ →⋆ₐ[ℂ]
      Matrix (FockConfig (Fin 2) p) (FockConfig (Fin 2) p) ℂ :=
  fermionicTwoSiteLift (V := Fin 2) (p := p) 0 1 fin_two_zero_ne_one
private lemma twoSiteLiftFin2_bijective (p : ℕ) : Function.Bijective (twoSiteLiftFin2 p) := by
  have hsurj : Function.Surjective (twoSiteLiftFin2 p) := by
    have hprod : ∀ l : List (Fin 2 × Fin (2 * p)), ∃ A, twoSiteLiftFin2 p A = majoranaProd l := by
      intro l; induction l with
      | nil => exact ⟨1, by simp [majoranaProd_nil]⟩
      | cons a l ih =>
        obtain ⟨B, hB⟩ := ih; rcases a with ⟨t, γ⟩; fin_cases t
        · refine ⟨twoSiteMajorana0 γ * B, ?_⟩; rw [map_mul, hB, majoranaProd_cons]
          exact congrArg (· * _) (fermionicTwoSiteLift_twoSiteMajorana0 0 1 fin_two_zero_ne_one γ)
        · refine ⟨twoSiteMajorana1 γ * B, ?_⟩; rw [map_mul, hB, majoranaProd_cons]
          exact congrArg (· * _) (fermionicTwoSiteLift_twoSiteMajorana1 0 1 fin_two_zero_ne_one γ)
    intro M
    choose g hg using fun I ↦ (majoranaMonomial_eq I ▸ hprod (lexList I) :
      ∃ A, twoSiteLiftFin2 p A = majoranaMonomial I)
    refine ⟨∑ I, majoranaCoeff M I • g I, ?_⟩
    rw [map_sum]; conv_rhs => rw [eq_sum_majoranaCoeff_smul_majoranaMonomial M]
    exact Finset.sum_congr rfl fun I _ ↦ by rw [map_smul, hg]
  have hfin : Module.finrank ℂ
        (Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) =
      Module.finrank ℂ (Matrix (FockConfig (Fin 2) p) (FockConfig (Fin 2) p) ℂ) := by
    rw [Module.finrank_matrix, Module.finrank_matrix, Module.finrank_self, mul_one, mul_one,
      card_fockConfig, Fintype.card_prod, card_siteConfig, Fintype.card_fin, pow_mul]; ring
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := (twoSiteLiftFin2 p).toLinearMap)).mpr hsurj, hsurj⟩
private def twoSiteStarAlgEquiv (p : ℕ) :
    Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ ≃⋆ₐ[ℂ]
      Matrix (FockConfig (Fin 2) p) (FockConfig (Fin 2) p) ℂ :=
  StarAlgEquiv.ofBijective (twoSiteLiftFin2 p) (twoSiteLiftFin2_bijective p)
private lemma twoSiteStarAlgEquiv_injective (p : ℕ) : Function.Injective (twoSiteStarAlgEquiv p) :=
  (twoSiteStarAlgEquiv p).injective
private lemma twoSiteStarAlgEquiv_trace (p : ℕ)
    (A : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    (twoSiteStarAlgEquiv p A).trace = A.trace := by
  let M := fermionicTwoSiteRdm (1 : Matrix (FockConfig (Fin 2) p) _ ℂ) 0 1 fin_two_zero_ne_one
  have hMtr : ∀ X, (M * X).trace = (twoSiteStarAlgEquiv p X).trace := fun X ↦ by
    change (M * X).trace = (fermionicTwoSiteLift (V := Fin 2) 0 1 fin_two_zero_ne_one X).trace
    rw [← Matrix.one_mul (fermionicTwoSiteLift _ _ _ X), ← trace_fermionicTwoSiteRdm_mul]
  have hcomm : ∀ X, M * X = X * M := fun X ↦ eq_of_trace_mul_eq fun Y ↦ by
    calc (M * X * Y).trace = (twoSiteStarAlgEquiv p (X * Y)).trace := by rw [Matrix.mul_assoc, hMtr]
      _ = (twoSiteStarAlgEquiv p (Y * X)).trace := by rw [map_mul, Matrix.trace_mul_comm, ← map_mul]
      _ = (X * M * Y).trace := by
          rw [← hMtr, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  let a₀ : SiteConfig p × SiteConfig p := (fun _ ↦ false, fun _ ↦ false)
  have hMscal : M = (M a₀ a₀) • 1 := by
    ext x y
    have hxy := congrFun (congrFun (hcomm (Matrix.single y a₀ (1 : ℂ))) x) a₀
    simp only [Matrix.mul_apply, Matrix.single_apply] at hxy
    rw [Finset.sum_eq_single y (fun _ _ hz ↦ by simp [hz.symm])
        (fun hm ↦ absurd (Finset.mem_univ _) hm),
      Finset.sum_eq_single a₀ (fun _ _ hz ↦ by simp [hz.symm])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)] at hxy
    by_cases h : x = y
    · subst h; simp only [ite_true, and_self, mul_one, one_mul] at hxy
      simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using hxy
    · simp only [Ne.symm h, ite_false, ite_true, and_true, mul_one, zero_mul] at hxy
      simpa only [Matrix.smul_apply, Matrix.one_apply_ne h, smul_eq_mul, mul_zero] using hxy
  have htr1 : M.trace = (2 ^ (2 * p) : ℂ) := by
    rw [trace_fermionicTwoSiteRdm, Matrix.trace_one, card_fockConfig, Fintype.card_fin, mul_comm]
    push_cast; rfl
  have htr2 : M.trace = M a₀ a₀ * (2 ^ (2 * p) : ℂ) := by
    conv_lhs => rw [hMscal]
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_prod, card_siteConfig]
    push_cast; rw [← pow_add, ← two_mul]
  have hsc : M a₀ a₀ = 1 :=
    mul_right_cancel₀ (by positivity : (2 ^ (2 * p) : ℂ) ≠ 0) (by simpa using htr2.symm.trans htr1)
  rw [← hMtr A, hMscal, hsc, one_smul, Matrix.one_mul]
private lemma twoSiteStarAlgEquiv_norm (p : ℕ)
    (A : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    ‖twoSiteStarAlgEquiv p A‖ = ‖A‖ := by
  let e := twoSiteStarAlgEquiv p
  have hspec : ∀ X, spectrum ℝ (e X) = spectrum ℝ X := fun X ↦ by
    ext r; simp only [spectrum.mem_iff]
    have hsub : algebraMap ℝ (Matrix (FockConfig (Fin 2) p) _ ℂ) r - e X =
        e (algebraMap ℝ (Matrix (SiteConfig p × SiteConfig p) _ ℂ) r - X) := by
      rw [IsScalarTower.algebraMap_apply ℝ ℂ (Matrix (FockConfig (Fin 2) p) _ ℂ),
        IsScalarTower.algebraMap_apply ℝ ℂ (Matrix (SiteConfig p × SiteConfig p) _ ℂ),
        map_sub, AlgHomClass.commutes e]
    rw [hsub]; refine not_congr ⟨fun h ↦ ?_, fun h ↦ h.map e.toRingHom⟩
    have h' : IsUnit (e.symm (e (algebraMap ℝ _ r - X))) := h.map e.symm.toRingHom
    rwa [StarAlgEquiv.symm_apply_apply] at h'
  have hsq : ‖e A‖ ^ 2 = ‖A‖ ^ 2 := by
    have h1 := Matrix.isGreatest_spectrum_conjTranspose_mul_self (e A)
    rw [show (e A)ᴴ * e A = e (Aᴴ * A) by
      rw [map_mul, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, map_star],
      hspec (Aᴴ * A)] at h1
    exact h1.unique (Matrix.isGreatest_spectrum_conjTranspose_mul_self A)
  nlinarith [norm_nonneg (e A), norm_nonneg A]
private lemma fermionicTwoSiteLift_symm_majoranaMonomial {V : Type*} [Fintype V] [LinearOrder V]
    {p : ℕ} (i j : V) (hij : i ≠ j) (J L : Finset (Fin (2 * p))) :
    fermionicTwoSiteLift i j hij
        ((twoSiteStarAlgEquiv p).symm (majoranaMonomial (pairFinsetEquiv p (J, L)))) =
      majoranaMonomial (J.image (i, ·)) * majoranaMonomial (L.image (j, ·)) := by
  let Φ := (fermionicTwoSiteLift (V := V) (p := p) i j hij).comp
    (twoSiteStarAlgEquiv p).symm.toStarAlgHom
  have h0 : ∀ γ, Φ (majoranaOp (V := Fin 2) 0 γ) = majoranaOp i γ := fun γ ↦ by
    change fermionicTwoSiteLift i j hij ((twoSiteStarAlgEquiv p).symm _) = _
    rw [(twoSiteStarAlgEquiv p).symm_apply_eq.mpr
      (fermionicTwoSiteLift_twoSiteMajorana0 0 1 fin_two_zero_ne_one γ).symm,
      fermionicTwoSiteLift_twoSiteMajorana0]
  have h1 : ∀ γ, Φ (majoranaOp (V := Fin 2) 1 γ) = majoranaOp j γ := fun γ ↦ by
    change fermionicTwoSiteLift i j hij ((twoSiteStarAlgEquiv p).symm _) = _
    rw [(twoSiteStarAlgEquiv p).symm_apply_eq.mpr
      (fermionicTwoSiteLift_twoSiteMajorana1 0 1 fin_two_zero_ne_one γ).symm,
      fermionicTwoSiteLift_twoSiteMajorana1]
  have hlist : ∀ (t : Fin 2) (l : List (Fin (2 * p))),
      Φ (majoranaProd (l.map (t, ·))) = majoranaProd (l.map (if t = 0 then i else j, ·)) := by
    intro t l; induction l with
    | nil => simp [majoranaProd_nil]
    | cons γ l ih =>
      rw [List.map_cons, List.map_cons, majoranaProd_cons, majoranaProd_cons, map_mul, ih]
      congr 1; fin_cases t <;> simp [h0, h1]
  change Φ (majoranaMonomial (pairFinsetEquiv p (J, L))) = _
  rw [majoranaMonomial_pairFinsetEquiv, map_mul]
  simp only [majoranaMonomial_eq, lexList_image_site]
  simpa using congrArg₂ (· * ·) (hlist 0 (J.sort (· ≤ ·))) (hlist 1 (L.sort (· ≤ ·)))
private lemma trace_majoranaMonomial_mul_rdm {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i j : V) (hij : i ≠ j)
    (J L : Finset (Fin (2 * p))) :
    (majoranaMonomial (pairFinsetEquiv p (J, L)) *
        twoSiteStarAlgEquiv p (fermionicTwoSiteRdm ρ i j hij)).trace =
      (majoranaMonomial (J.image (i, ·)) * majoranaMonomial (L.image (j, ·)) * ρ).trace := by
  rw [← StarAlgEquiv.apply_symm_apply (twoSiteStarAlgEquiv p) (majoranaMonomial _),
    ← map_mul (twoSiteStarAlgEquiv p), twoSiteStarAlgEquiv_trace p,
    Matrix.trace_mul_comm _ (fermionicTwoSiteRdm ρ i j hij), trace_fermionicTwoSiteRdm_mul,
    fermionicTwoSiteLift_symm_majoranaMonomial i j hij J L, Matrix.trace_mul_comm]
private lemma totalParity_conj_majoranaProd {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ} :
    ∀ l : List (V × Fin (2 * p)),
      totalParity * majoranaProd l * totalParity = ((-1 : ℂ) ^ l.length) • majoranaProd l
  | [] => by simp [majoranaProd_nil, totalParity_mul_self]
  | a :: l => by
    rw [majoranaProd_cons, List.length_cons, pow_succ',
      show totalParity * (majoranaOp a.1 a.2 * majoranaProd l) * totalParity =
        (totalParity * majoranaOp a.1 a.2 * totalParity) *
          (totalParity * majoranaProd l * totalParity) by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc totalParity totalParity, totalParity_mul_self, Matrix.one_mul],
      totalParity_conj_majoranaProd l, totalParity_conj_majoranaOp, Matrix.neg_mul,
      Matrix.mul_smul, ← neg_smul, neg_eq_neg_one_mul]

private lemma exists_oddOdd_dual_op {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hρ : IsFermionicState ρ)
    (i j : V) (hij : i ≠ j) :
    ∃ A : Matrix (FockConfig (Fin 2) p) (FockConfig (Fin 2) p) ℂ,
      A.IsHermitian ∧ ‖A‖ ≤ 1 ∧
      (∀ J L : Finset (Fin (2 * p)), ¬(Odd J.card ∧ Odd L.card) →
        majoranaCoeff A (pairFinsetEquiv p (J, L)) = 0) ∧
      Matrix.schattenNorm 1
        (fermionicTwoSiteRdm ρ i j hij - fermionicTwoSiteRdm (parityChannel ρ) i j hij) =
        Complex.re (A * twoSiteStarAlgEquiv p (fermionicTwoSiteRdm ρ i j hij)).trace := by
  let ω := fermionicTwoSiteRdm ρ i j hij; let σ := fermionicTwoSiteRdm (parityChannel ρ) i j hij
  let Δ := ω - σ; let e := twoSiteStarAlgEquiv p
  obtain ⟨U, hUH, hUnorm, hUtr⟩ := exists_isHermitian_opNorm_le_one_trace_mul_eq
    ((fermionicTwoSiteRdm_isHermitian hρ.1.isHermitian i j hij).sub
      (fermionicTwoSiteRdm_isHermitian (parityChannel_isFermionicState hρ.1).1.isHermitian i j hij))
  let A₀ := e U
  have hA₀H : A₀.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, ← map_star,
      Matrix.star_eq_conjTranspose, hUH.eq]
  have hA₀norm : ‖A₀‖ ≤ 1 := (twoSiteStarAlgEquiv_norm p U).le.trans hUnorm
  let A : Matrix (FockConfig (Fin 2) p) (FockConfig (Fin 2) p) ℂ :=
    (1 / 4 : ℂ) • (A₀ - localParity 0 * A₀ * localParity 0 -
      localParity 1 * A₀ * localParity 1 + totalParity * A₀ * totalParity)
  have hAH : A.IsHermitian := by
    have hc : ∀ W : Matrix (FockConfig (Fin 2) p) _ ℂ, Wᴴ = W → (W * A₀ * W)ᴴ = W * A₀ * W :=
      fun W hW ↦ by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hW, hA₀H.eq,
        Matrix.mul_assoc]
    rw [Matrix.IsHermitian]
    simp only [A, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      hA₀H.eq, hc _ (localParity_isHermitian 0).eq, hc _ (localParity_isHermitian 1).eq,
      hc _ totalParity_isHermitian.eq, star_div₀, star_one, star_ofNat]
  have hcn : ∀ W : Matrix (FockConfig (Fin 2) p) _ ℂ, Wᴴ = W → W * W = 1 → ‖W * A₀ * W‖ ≤ 1 := by
    intro W hW hW2
    let Wu : Matrix.unitaryGroup (FockConfig (Fin 2) p) ℂ :=
      ⟨W, by rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hW, hW2]⟩
    have h1 : ‖(Wu : Matrix _ _ ℂ) * A₀ * (Wu : Matrix _ _ ℂ)‖ = ‖A₀‖ := by
      rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    exact h1.le.trans hA₀norm
  have hAnorm : ‖A‖ ≤ 1 := by
    have h0 := hcn _ (localParity_isHermitian 0).eq (localParity_mul_self 0)
    have h1 := hcn _ (localParity_isHermitian 1).eq (localParity_mul_self 1)
    have h2 := hcn _ totalParity_isHermitian.eq totalParity_mul_self
    have hsum : ‖A₀ - localParity 0 * A₀ * localParity 0 - localParity 1 * A₀ * localParity 1 +
        totalParity * A₀ * totalParity‖ ≤ 4 := by
      have := (norm_sub_le A₀ _).trans (add_le_add hA₀norm h0)
      have := (norm_sub_le _ _).trans (add_le_add this h1)
      have := (norm_add_le _ _).trans (add_le_add this h2); linarith
    rw [norm_smul, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]; linarith
  have hP₂m : ∀ J L : Finset (Fin (2 * p)),
      totalParity * majoranaMonomial (pairFinsetEquiv p (J, L)) * totalParity =
        ((-1 : ℂ) ^ (J.card + L.card)) • majoranaMonomial (pairFinsetEquiv p (J, L)) := fun J L ↦ by
    rw [show majoranaMonomial (pairFinsetEquiv p (J, L)) =
        majoranaProd ((J.sort (· ≤ ·)).map (0, ·) ++ (L.sort (· ≤ ·)).map (1, ·)) by
      rw [majoranaMonomial_pairFinsetEquiv, majoranaMonomial_eq, majoranaMonomial_eq,
        lexList_image_site, lexList_image_site, majoranaProd_append],
      totalParity_conj_majoranaProd, List.length_append, List.length_map, List.length_map,
      Finset.length_sort, Finset.length_sort]
  have hcoeff : ∀ J L : Finset (Fin (2 * p)), ¬(Odd J.card ∧ Odd L.card) →
      majoranaCoeff A (pairFinsetEquiv p (J, L)) = 0 := fun J L hnot ↦ by
    rw [majoranaCoeff_eq_trace]
    have hcm : ∀ W : Matrix (FockConfig (Fin 2) p) _ ℂ, Wᴴ = W →
        ((majoranaMonomial (pairFinsetEquiv p (J, L)))ᴴ * (W * A₀ * W)).trace =
          ((W * majoranaMonomial (pairFinsetEquiv p (J, L)) * W)ᴴ * A₀).trace := fun W hW ↦ by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hW, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm _ W]; simp only [Matrix.mul_assoc]
    have hst : ∀ n : ℕ, star ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n := fun _ ↦ by
      rw [star_pow, star_neg, star_one]
    have htrA : ((majoranaMonomial (pairFinsetEquiv p (J, L)))ᴴ * A).trace =
        ((1 - (-1 : ℂ) ^ J.card - (-1 : ℂ) ^ L.card + (-1 : ℂ) ^ (J.card + L.card)) / 4) *
          ((majoranaMonomial (pairFinsetEquiv p (J, L)))ᴴ * A₀).trace := by
      simp only [A, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_smul,
        Matrix.trace_add, Matrix.trace_sub, smul_eq_mul, hcm _ (localParity_isHermitian 0).eq,
        hcm _ (localParity_isHermitian 1).eq, hcm _ totalParity_isHermitian.eq,
        localParity_conj_majoranaMonomial, pairFinsetEquiv_filter_card, hP₂m J L,
        Matrix.conjTranspose_smul, Matrix.smul_mul, hst, ite_true, fin_two_zero_ne_one.symm,
        ite_false]; ring
    have hzero : 1 - (-1 : ℂ) ^ J.card - (-1 : ℂ) ^ L.card + (-1 : ℂ) ^ (J.card + L.card) = 0 := by
      rw [pow_add]; rcases Nat.even_or_odd J.card with hJe | hJo
      · rw [hJe.neg_one_pow]; ring
      · rw [(Nat.not_odd_iff_even.mp fun hLo ↦ hnot ⟨hJo, hLo⟩).neg_one_pow]; ring
    rw [htrA, hzero, zero_div, zero_mul, mul_zero]
  have hP₂ω : totalParity * e ω * totalParity = e ω := eq_of_trace_mul_pairMonomial fun J L ↦ by
    let B := majoranaMonomial (V := Fin 2) (p := p) (pairFinsetEquiv p (J, L))
    let M := majoranaMonomial (V := V) (p := p) (J.image (i, ·)) * majoranaMonomial (L.image (j, ·))
    have hPM : totalParity * M * totalParity = ((-1 : ℂ) ^ (J.card + L.card)) • M := by
      rw [show M = majoranaProd ((J.sort (· ≤ ·)).map (i, ·) ++ (L.sort (· ≤ ·)).map (j, ·)) by
        simp only [M, majoranaMonomial_eq, lexList_image_site, majoranaProd_append],
        totalParity_conj_majoranaProd, List.length_append, List.length_map, List.length_map,
        Finset.length_sort, Finset.length_sort]
    calc (totalParity * e ω * totalParity * B).trace = (e ω * (totalParity * B * totalParity)).trace
          := by simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm totalParity]
                simp only [Matrix.mul_assoc]
      _ = ((-1 : ℂ) ^ (J.card + L.card)) * (B * e ω).trace := by
          rw [hP₂m J L, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
      _ = ((totalParity * M * totalParity) * ρ).trace := by
          rw [trace_majoranaMonomial_mul_rdm ρ i j hij J L, hPM, Matrix.smul_mul,
            Matrix.trace_smul, smul_eq_mul]
      _ = (M * (totalParity * ρ * totalParity)).trace := by
          simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm totalParity]
          simp only [Matrix.mul_assoc]
      _ = (e ω * B).trace := by
          rw [← hρ.2.eq, Matrix.mul_assoc ρ totalParity totalParity, totalParity_mul_self,
            Matrix.mul_one, ← trace_majoranaMonomial_mul_rdm ρ i j hij J L, Matrix.trace_mul_comm]
  have htr_eq : (A * e ω).trace = (U * Δ).trace := by
    have hΔ' : e Δ = e ω - parityChannel (e ω) := by
      dsimp only [Δ, σ]; rw [fermionicTwoSiteRdm_parityChannel ρ i j hij, map_sub]
      exact congrArg (e ω - ·) (parityChannel_fermionicTwoSiteLift 0 1 fin_two_zero_ne_one ω).symm
    rw [← twoSiteStarAlgEquiv_trace p, map_mul, hΔ']
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hAxy : A x y = ((1 - siteParitySign (x 0) * siteParitySign (y 0)) / 2) *
        ((1 - siteParitySign (x 1) * siteParitySign (y 1)) / 2) * A₀ x y := by
      simp only [A, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
        localParity_eq_diagonal, totalParity_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Fin.prod_univ_two]; ring
    have hev : (siteParitySign (x 0) * siteParitySign (y 0)) *
        (siteParitySign (x 1) * siteParitySign (y 1)) * e ω y x = e ω y x := by
      have h := congrFun (congrFun hP₂ω y) x
      simp only [totalParity_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Fin.prod_univ_two] at h; linear_combination h
    have hpm : ∀ s t : SiteConfig p, siteParitySign s * siteParitySign t = 1 ∨
        siteParitySign s * siteParitySign t = -1 := fun s t ↦ by
      rcases siteParitySign_eq_one_or_neg_one s with hs | hs <;>
        rcases siteParitySign_eq_one_or_neg_one t with ht | ht <;> simp [hs, ht]
    rw [hAxy, Matrix.sub_apply, parityChannel_apply, Fin.prod_univ_two,
      mul_comm (siteParitySign (y 0)), mul_comm (siteParitySign (y 1))]
    rcases hpm (x 0) (y 0) with ha | ha <;> rcases hpm (x 1) (y 1) with hb | hb
    · simp only [ha, hb]; ring
    · simp only [ha, hb] at hev ⊢
      simp [(mul_eq_zero.mp (by linear_combination -hev : (2 : ℂ) * e ω y x = 0)).resolve_left
        two_ne_zero]
    · simp only [ha, hb] at hev ⊢
      simp [(mul_eq_zero.mp (by linear_combination -hev : (2 : ℂ) * e ω y x = 0)).resolve_left
        two_ne_zero]
    · simp only [ha, hb]; ring
  exact ⟨A, hAH, hAnorm, hcoeff, by rw [htr_eq, hUtr]⟩

private def oddSubsets (p : ℕ) : Finset (Finset (Fin (2 * p))) :=
  Finset.univ.filter fun J ↦ Odd J.card

private lemma oddSubsets_zero : oddSubsets 0 = ∅ := by
  ext J; simp only [oddSubsets, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  rw [Finset.eq_empty_of_forall_notMem (s := J) fun x _ ↦ Fin.elim0 x]; decide

private lemma card_oddSubsets_real (p : ℕ) (hp : 1 ≤ p) :
    ((oddSubsets p).card : ℝ) = (2 : ℝ) ^ (2 * p) / 2 := by
  have halt : ∑ J : Finset (Fin (2 * p)), (-1 : ℝ) ^ J.card = 0 := by
    have h := Finset.prod_add (fun _ : Fin (2 * p) ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) Finset.univ
    simp only [neg_add_cancel, Finset.powerset_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, zero_pow (by omega : 2 * p ≠ 0), one_pow, mul_one] at h
    exact h.symm
  have hdiff : ∑ J : Finset (Fin (2 * p)), (1 - (-1 : ℝ) ^ J.card) = (2 : ℝ) ^ (2 * p) := by
    rw [Finset.sum_sub_distrib, halt, sub_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have hodd : ∑ J : Finset (Fin (2 * p)), (1 - (-1 : ℝ) ^ J.card) =
      2 * ((oddSubsets p).card : ℝ) := by
    rw [show ∑ J : Finset (Fin (2 * p)), (1 - (-1 : ℝ) ^ J.card) =
        ∑ J : Finset (Fin (2 * p)), if Odd J.card then (2 : ℝ) else 0 from
      Finset.sum_congr rfl fun J _ ↦ by
        rcases Nat.even_or_odd J.card with h | h
        · simp [h.neg_one_pow, Nat.not_odd_iff_even.mpr h]
        · simp [h.neg_one_pow, h]; norm_num, ← Finset.sum_filter]
    simp [oddSubsets, mul_comm]
  linarith

private lemma sum_sq_norm_oddOdd_le_one {p : ℕ}
    {A : Matrix (FockConfig (Fin 2) p) (FockConfig (Fin 2) p) ℂ} (hAn : ‖A‖ ≤ 1) :
    ∑ J ∈ oddSubsets p, ∑ L ∈ oddSubsets p,
      ‖majoranaCoeff A (pairFinsetEquiv p (J, L))‖ ^ 2 ≤ 1 := by
  have hsub : ∑ J ∈ oddSubsets p, ∑ L ∈ oddSubsets p,
      ‖majoranaCoeff A (pairFinsetEquiv p (J, L))‖ ^ 2 ≤
      ∑ I : Finset (Fin 2 × Fin (2 * p)), ‖majoranaCoeff A I‖ ^ 2 := by
    rw [← Equiv.sum_comp (pairFinsetEquiv p), Fintype.sum_prod_type]
    exact (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact hsub.trans ((sum_norm_sq_majoranaCoeff_le_opNorm_sq A).trans
    (by nlinarith [norm_nonneg A]))

private lemma re_trace_oddOdd_mul_rdm {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    {A : Matrix (FockConfig (Fin 2) p) (FockConfig (Fin 2) p) ℂ}
    (hAc : ∀ J L, ¬(Odd J.card ∧ Odd L.card) → majoranaCoeff A (pairFinsetEquiv p (J, L)) = 0)
    (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i j : V) (hij : i ≠ j) :
    Complex.re (A * twoSiteStarAlgEquiv p (fermionicTwoSiteRdm ρ i j hij)).trace =
      ∑ J ∈ oddSubsets p, ∑ L ∈ oddSubsets p,
        Complex.re ((majoranaCoeff A (pairFinsetEquiv p (J, L)) •
          (majoranaMonomial (J.image (i, ·)) * majoranaMonomial (L.image (j, ·)))) * ρ).trace := by
  have hA : A = ∑ J ∈ oddSubsets p, ∑ L ∈ oddSubsets p,
      majoranaCoeff A (pairFinsetEquiv p (J, L)) •
        majoranaMonomial (pairFinsetEquiv p (J, L)) := by
    conv_lhs => rw [eq_sum_majoranaCoeff_smul_majoranaMonomial A]
    rw [← Equiv.sum_comp (pairFinsetEquiv p), Fintype.sum_prod_type,
      ← Finset.sum_subset (Finset.subset_univ (oddSubsets p))]
    · refine Finset.sum_congr rfl fun J _ ↦ by
        rw [← Finset.sum_subset (Finset.subset_univ (oddSubsets p))]
        intro L _ hL; simp [hAc J L fun h ↦ hL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)]
    · intro J _ hJ; exact Finset.sum_eq_zero fun L _ ↦ by
        simp [hAc J L fun h ↦ hJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩)]
  conv_lhs => rw [hA]
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  congr 1; rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
    trace_majoranaMonomial_mul_rdm ρ i j hij J L]

private lemma sum_oddOdd_le_card_mul_sqrt {p : ℕ} (f : Finset (Fin (2 * p)) →
    Finset (Fin (2 * p)) → ℝ) (hf : ∀ J ∈ oddSubsets p, ∀ L ∈ oddSubsets p, 0 ≤ f J L)
    {B : ℝ} (hB : 0 ≤ B) (hsq : ∑ J ∈ oddSubsets p, ∑ L ∈ oddSubsets p, f J L ^ 2 ≤ B) :
    ∑ J ∈ oddSubsets p, ∑ L ∈ oddSubsets p, f J L ≤ ((oddSubsets p).card : ℝ) * Real.sqrt B := by
  refine (sq_le_sq₀ (Finset.sum_nonneg fun J hJ ↦ Finset.sum_nonneg fun L hL ↦ hf J hJ L hL)
    (by positivity)).mp ?_
  rw [show ∑ J ∈ oddSubsets p, ∑ L ∈ oddSubsets p, f J L =
      ∑ q ∈ oddSubsets p ×ˢ oddSubsets p, (1 : ℝ) * f q.1 q.2 by rw [Finset.sum_product]; simp]
  refine (Finset.sum_mul_sq_le_sq_mul_sq (oddSubsets p ×ˢ oddSubsets p) (fun _ ↦ (1 : ℝ))
    (fun q ↦ f q.1 q.2)).trans ?_
  rw [show ∑ _q ∈ oddSubsets p ×ˢ oddSubsets p, (1 : ℝ) ^ 2 = ((oddSubsets p).card : ℝ) ^ 2 by
      simp [Finset.card_product, sq], Finset.sum_product, mul_pow, Real.sq_sqrt hB]
  exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

private lemma sqrt_div_self_eq_inv_sqrt {x : ℝ} (hx : 0 < x) :
    Real.sqrt x / x = 1 / Real.sqrt x := by
  rw [div_eq_div_iff hx.ne' (Real.sqrt_pos.mpr hx).ne', one_mul, Real.mul_self_sqrt hx.le]

end MajoranaHelpers

/-! ### Section 3: Monogamy of Fermionic Two-Site Correlations -/

section MonogamyBounds

variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}

/-- Two-site anti-symmetric correlation `‖ρ^{i,j} - σ_ρ^{i,j}‖₁` for `i ≠ j` (and `0` for
`i = j`). -/
def fermionicPairCorr (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i j : V) : ℝ :=
  if hij : i ≠ j then Matrix.schattenNorm 1
    (fermionicTwoSiteRdm ρ i j hij - fermionicTwoSiteRdm (parityChannel ρ) i j hij)
  else 0

/-- Evaluation of `fermionicPairCorr` on distinct sites `i ≠ j`. -/
theorem fermionicPairCorr_of_ne (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) {i j : V}
    (hij : i ≠ j) : fermionicPairCorr ρ i j = Matrix.schattenNorm 1
      (fermionicTwoSiteRdm ρ i j hij - fermionicTwoSiteRdm (parityChannel ρ) i j hij) := by
  simp [fermionicPairCorr, hij]
/-- Nonnegativity of `fermionicPairCorr`. -/
theorem fermionicPairCorr_nonneg (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i j : V) :
    0 ≤ fermionicPairCorr ρ i j := by
  unfold fermionicPairCorr; split_ifs; exacts [Matrix.schattenNorm_nonneg 1 _, le_rfl]
/-- Symmetry of `fermionicPairCorr` under site exchange. -/
theorem fermionicPairCorr_symm (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i j : V) :
    fermionicPairCorr ρ i j = fermionicPairCorr ρ j i := by
  by_cases hij : i ≠ j
  · rw [fermionicPairCorr_of_ne ρ hij, fermionicPairCorr_of_ne ρ hij.symm,
      ← fermionicTwoSiteRdm_sub, ← fermionicTwoSiteRdm_sub]
    exact (fermionicTwoSiteRdm_swap_schattenNorm_one (ρ - parityChannel ρ) i j hij).symm
  · have h := not_ne_iff.mp hij; subst h; rfl
/-- Total anti-symmetric two-site correlation `Γ_i = ∑_{j ∈ N_G(i)} ‖ρ^{i,j} - σ_ρ^{i,j}‖₁`
between site `i` and its neighbors in `G`. -/
def fermionicSiteCorr (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i : V) : ℝ :=
  ∑ j ∈ G.neighborFinset i, fermionicPairCorr ρ i j
/-- Nonnegativity of `fermionicSiteCorr`. -/
theorem fermionicSiteCorr_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i : V) :
    0 ≤ fermionicSiteCorr G ρ i := Finset.sum_nonneg fun _ _ ↦ fermionicPairCorr_nonneg ρ i _
private lemma fermionicSiteCorr_le_card_odd_mul_sqrt (G : SimpleGraph V) [DecidableRel G.Adj]
    {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hρ : IsFermionicState ρ) (i : V) :
    fermionicSiteCorr G ρ i ≤ ((oddSubsets p).card : ℝ) * Real.sqrt (G.degree i) := by
  classical
  let E := G.neighborFinset i
  have hEx : ∀ j : V, ∃ A : Matrix (FockConfig (Fin 2) p) (FockConfig (Fin 2) p) ℂ,
      A.IsHermitian ∧ ‖A‖ ≤ 1 ∧
      (∀ J L, ¬(Odd J.card ∧ Odd L.card) → majoranaCoeff A (pairFinsetEquiv p (J, L)) = 0) ∧
      (∀ hj : j ∈ E, fermionicPairCorr ρ i j = Complex.re (A * twoSiteStarAlgEquiv p
        (fermionicTwoSiteRdm ρ i j (G.ne_of_adj ((G.mem_neighborFinset i j).mp hj)))).trace) := by
    intro j; by_cases hj : j ∈ E
    · have hij := G.ne_of_adj ((G.mem_neighborFinset i j).mp hj)
      obtain ⟨A, hAH, hAn, hAc, hAtr⟩ := exists_oddOdd_dual_op hρ i j hij
      exact ⟨A, hAH, hAn, hAc, fun _ ↦ (fermionicPairCorr_of_ne ρ hij).trans hAtr⟩
    · exact ⟨0, Matrix.isHermitian_zero, by simp, fun _ _ _ ↦ by
        rw [majoranaCoeff_eq_trace, Matrix.mul_zero, Matrix.trace_zero, mul_zero],
        fun h ↦ absurd h hj⟩
  choose A hAH hAn hAc hAtr using hEx
  let c : V → Finset (Fin (2 * p)) → Finset (Fin (2 * p)) → ℂ :=
    fun j J L ↦ majoranaCoeff (A j) (pairFinsetEquiv p (J, L))
  have hsum_eq : fermionicSiteCorr G ρ i = ∑ J ∈ oddSubsets p, ∑ L ∈ oddSubsets p,
      Complex.re ((majoranaMonomial (J.image (i, ·)) *
        (∑ j ∈ E, c j J L • majoranaMonomial (L.image (j, ·)))) * ρ).trace := by
    rw [fermionicSiteCorr, Finset.sum_congr rfl fun j hj ↦ by
        rw [hAtr j hj, re_trace_oddOdd_mul_rdm (hAc j) ρ i j _], Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, Finset.mul_sum]
    congr 3; exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_smul]
  have hle1 : fermionicSiteCorr G ρ i ≤ ∑ J ∈ oddSubsets p, ∑ L ∈ oddSubsets p,
      Real.sqrt (∑ j ∈ E, ‖c j J L‖ ^ 2) := by
    rw [hsum_eq]; refine Finset.sum_le_sum fun J _ ↦ Finset.sum_le_sum fun L hL ↦ ?_
    have hnormL : ‖∑ j ∈ E, c j J L • majoranaMonomial (V := V) (p := p) (L.image (j, ·))‖ =
        Real.sqrt (∑ j ∈ E, ‖c j J L‖ ^ 2) :=
      l2_opNorm_eq_sqrt_of_mul_self (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (conjTranspose_mul_sum_of_anticomm E (fun j ↦ c j J L)
          (fun j ↦ majoranaMonomial (L.image (j, ·)))
          (fun _ _ ↦ majoranaMonomial_conjTranspose_mul_self _)
          (fun _ _ _ _ hjk ↦ siteImg_conjTranspose_anticomm hjk (Finset.mem_filter.mp hL).2)
          fun j _ k _ ↦ by simp only [c, star_majoranaCoeff_of_isHermitian (hAH j),
            star_majoranaCoeff_of_isHermitian (hAH k)]; ring)
    calc Complex.re _ ≤ |Complex.re _| := le_abs_self _
      _ ≤ ‖majoranaMonomial (J.image (i, ·)) *
            (∑ j ∈ E, c j J L • majoranaMonomial (L.image (j, ·)))‖ *
            Matrix.schattenNorm 1 ρ := re_trace_mul_le_opNorm_mul_schattenNorm_one _ _
      _ ≤ ‖majoranaMonomial (V := V) (p := p) (J.image (i, ·))‖ *
            ‖∑ j ∈ E, c j J L • majoranaMonomial (L.image (j, ·))‖ := by
            rw [schattenNorm_one_of_isDensityMatrix hρ.1, mul_one]; exact norm_mul_le _ _
      _ = Real.sqrt (∑ j ∈ E, ‖c j J L‖ ^ 2) := by
            rw [l2_opNorm_of_unitary (majoranaMonomial_conjTranspose_mul_self _), one_mul, hnormL]
  refine hle1.trans (sum_oddOdd_le_card_mul_sqrt _ (fun _ _ _ _ ↦ Real.sqrt_nonneg _)
    (Nat.cast_nonneg _) ?_)
  calc ∑ J ∈ oddSubsets p, ∑ L ∈ oddSubsets p, (Real.sqrt (∑ j ∈ E, ‖c j J L‖ ^ 2)) ^ 2
      = ∑ J ∈ oddSubsets p, ∑ L ∈ oddSubsets p, ∑ j ∈ E, ‖c j J L‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = ∑ j ∈ E, ∑ J ∈ oddSubsets p, ∑ L ∈ oddSubsets p, ‖c j J L‖ ^ 2 := by
          rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    _ ≤ ∑ _j ∈ E, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ sum_sq_norm_oddOdd_le_one (hAn j)
    _ = (G.degree i : ℝ) := by simp [E, SimpleGraph.card_neighborFinset_eq_degree]
/-- When `p = 0`, every fermionic state has zero two-site anti-symmetric correlation. -/
theorem fermionicSiteCorr_eq_zero_of_p_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    {ρ : Matrix (FockConfig V 0) (FockConfig V 0) ℂ} (hρ : IsFermionicState ρ) (i : V) :
    fermionicSiteCorr G ρ i = 0 := by
  have hle := fermionicSiteCorr_le_card_odd_mul_sqrt G hρ i
  rw [oddSubsets_zero, Finset.card_empty, Nat.cast_zero, zero_mul] at hle
  exact le_antisymm hle (fermionicSiteCorr_nonneg G ρ i)
/-- Tightened Parseval bound: `Γ_i ≤ (2^{2p} / 2) √(deg_G(i))` for all `p : ℕ`. -/
theorem fermionicSiteCorr_le_parseval (G : SimpleGraph V) [DecidableRel G.Adj]
    {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hρ : IsFermionicState ρ) (i : V) :
    fermionicSiteCorr G ρ i ≤ (2 : ℝ) ^ (2 * p) / 2 * Real.sqrt (G.degree i) := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [fermionicSiteCorr_eq_zero_of_p_zero G hρ i]; positivity
  · simpa [card_oddSubsets_real p (Nat.pos_of_ne_zero hp)] using
      fermionicSiteCorr_le_card_odd_mul_sqrt G hρ i
/-- Strengthened `2^{4p} / 8` bound on the site correlation sum (valid for all `p : ℕ`). -/
theorem fermionicSiteCorr_le_eighth (G : SimpleGraph V) [DecidableRel G.Adj]
    {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hρ : IsFermionicState ρ) (i : V) :
    fermionicSiteCorr G ρ i ≤ (2 : ℝ) ^ (4 * p) / 8 * Real.sqrt (G.degree i) := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [fermionicSiteCorr_eq_zero_of_p_zero G hρ i]; positivity
  · refine (fermionicSiteCorr_le_parseval G hρ i).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have hle : (2 : ℝ) ^ (2 * p + 2) ≤ (2 : ℝ) ^ (4 * p) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at hle; linarith
/-- Site correlation sum bound `Γ_i ≤ (2^{4p} / 4) √(deg_G(i))`. -/
theorem fermionicSiteCorr_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hρ : IsFermionicState ρ) (i : V) :
    fermionicSiteCorr G ρ i ≤ (2 : ℝ) ^ (4 * p) / 4 * Real.sqrt (G.degree i) :=
  (fermionicSiteCorr_le_eighth G hρ i).trans (mul_le_mul_of_nonneg_right
    (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (4 * p)]) (Real.sqrt_nonneg _))
private lemma inv_nat_mul_sqrt_eq {c k : ℝ} (hk : k ≠ 0) {d : ℕ} (hd : d ≠ 0) :
    (d : ℝ)⁻¹ * (c / k * Real.sqrt d) = c / (k * Real.sqrt d) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  calc (d : ℝ)⁻¹ * (c / k * Real.sqrt d) = (c / k) * (Real.sqrt d / d) := by ring
    _ = (c / k) * (1 / Real.sqrt d) := by rw [sqrt_div_self_eq_inv_sqrt hdpos]
    _ = c / (k * Real.sqrt d) := by field_simp [hk]
/-- Tightened Parseval site-average monogamy bound for fermionic two-site correlations. -/
theorem fermionic_monogamy_site_avg_parseval (G : SimpleGraph V) [DecidableRel G.Adj]
    {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hρ : IsFermionicState ρ) (i : V) :
    (G.degree i : ℝ)⁻¹ * fermionicSiteCorr G ρ i ≤
      (2 : ℝ) ^ (2 * p) / (2 * Real.sqrt (G.degree i)) := by
  rcases eq_or_ne (G.degree i) 0 with hd | hd
  · simp [hd]
  · exact (mul_le_mul_of_nonneg_left (fermionicSiteCorr_le_parseval G hρ i)
      (by positivity)).trans_eq (inv_nat_mul_sqrt_eq two_ne_zero hd)
/-- Monogamy of fermionic two-site correlations around a site `i`: the uniform average of
`‖ρ^{i,j} - σ_ρ^{i,j}‖₁` over `j ∈ N_G(i)` is at most `2^{4p} / (4 √(deg_G(i)))`. -/
theorem fermionic_monogamy_site_avg (G : SimpleGraph V) [DecidableRel G.Adj]
    {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hρ : IsFermionicState ρ) (i : V) :
    (G.degree i : ℝ)⁻¹ * fermionicSiteCorr G ρ i ≤
      (2 : ℝ) ^ (4 * p) / (4 * Real.sqrt (G.degree i)) := by
  rcases eq_or_ne (G.degree i) 0 with hd | hd
  · simp [hd]
  · exact (mul_le_mul_of_nonneg_left (fermionicSiteCorr_le G hρ i) (by positivity)).trans_eq
      (inv_nat_mul_sqrt_eq (by norm_num) hd)

/-! ### Section 4: Edge-Averaged Monogamy, Vertex Covers, Regular Graphs, and Stars -/

/-- Unordered-edge two-site anti-symmetric correlation `‖ρ^{i,j} - σ_ρ^{i,j}‖₁` on `e : Sym2 V`. -/
def fermionicEdgeCorr (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fermionicPairCorr ρ, fermionicPairCorr_symm ρ⟩ e
/-- Evaluation of `fermionicEdgeCorr` on an unordered pair `s(i, j)`. -/
@[simp] theorem fermionicEdgeCorr_mk (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i j : V) :
    fermionicEdgeCorr ρ s(i, j) = fermionicPairCorr ρ i j := rfl
/-- Nonnegativity of `fermionicEdgeCorr`. -/
theorem fermionicEdgeCorr_nonneg (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) (e : Sym2 V) :
    0 ≤ fermionicEdgeCorr ρ e := by
  induction e using Sym2.ind with | _ u v => exact fermionicPairCorr_nonneg ρ u v
/-- Uniform average of `‖ρ^{i,j} - σ_ρ^{i,j}‖₁` over the edge set of `G`. -/
def fermionicEdgeAvg (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) : ℝ :=
  (G.edgeFinset.card : ℝ)⁻¹ * ∑ e ∈ G.edgeFinset, fermionicEdgeCorr ρ e
private lemma sum_siteCorr_eq_filter_prod (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) (S : Finset V) :
    ∑ i ∈ S, fermionicSiteCorr G ρ i =
      ∑ q ∈ (S ×ˢ Finset.univ).filter fun q : V × V ↦ G.Adj q.1 q.2,
        fermionicPairCorr ρ q.1 q.2 := by
  let g : V × V → ℝ := fun q ↦ if G.Adj q.1 q.2 then fermionicPairCorr ρ q.1 q.2 else 0
  have h1 : ∑ i ∈ S, fermionicSiteCorr G ρ i = ∑ i ∈ S, ∑ j : V, g (i, j) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [fermionicSiteCorr, show G.neighborFinset i = Finset.univ.filter (G.Adj i) by
        ext j; simp [SimpleGraph.mem_neighborFinset], Finset.sum_filter]
  rw [h1, ← Finset.sum_product S (Finset.univ : Finset V) g, Finset.sum_filter]
/-- Weighted handshake identity: summing `Γ_i` over all vertices counts every edge twice. -/
theorem sum_fermionicSiteCorr_eq_two_mul_sum_edgeCorr (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    ∑ i : V, fermionicSiteCorr G ρ i = 2 * ∑ e ∈ G.edgeFinset, fermionicEdgeCorr ρ e := by
  classical
  rw [sum_siteCorr_eq_filter_prod G ρ Finset.univ,
    ← Finset.sum_fiberwise_of_maps_to (g := fun q : V × V ↦ s(q.1, q.2)) (t := G.edgeFinset)
      (fun q hq ↦ by simpa [SimpleGraph.mem_edgeFinset] using (Finset.mem_filter.mp hq).2),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have hfib : ((Finset.univ ×ˢ Finset.univ).filter fun q : V × V ↦ G.Adj q.1 q.2).filter
        (fun q ↦ s(q.1, q.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [huv, huv.symm],
        h⟩⟩
    rw [hfib, Finset.sum_pair (fun h ↦ G.ne_of_adj huv (Prod.mk.inj h).1),
      fermionicPairCorr_symm ρ v u, fermionicEdgeCorr_mk, two_mul]
/-- The edge-averaged anti-symmetric correlation equals `(2 |E|)⁻¹ ∑_{i ∈ V} Γ_i`. -/
theorem fermionicEdgeAvg_eq_half_sum_siteCorr (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) :
    fermionicEdgeAvg G ρ = (2 * (G.edgeFinset.card : ℝ))⁻¹ * ∑ i : V, fermionicSiteCorr G ρ i := by
  rw [fermionicEdgeAvg, sum_fermionicSiteCorr_eq_two_mul_sum_edgeCorr, mul_inv_rev]; ring
/-- Edge-set average monogamy bound obtained by summing site monogamy over all vertices. -/
theorem fermionic_monogamy_edge_avg (G : SimpleGraph V) [DecidableRel G.Adj]
    {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hρ : IsFermionicState ρ) :
    fermionicEdgeAvg G ρ ≤
      ∑ i : V, (2 : ℝ) ^ (4 * p) * Real.sqrt (G.degree i) / (8 * (G.edgeFinset.card : ℝ)) := by
  rw [fermionicEdgeAvg_eq_half_sum_siteCorr]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ fermionicSiteCorr_le G hρ i)
    (by positivity)).trans_eq ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Summing `Γ_i` over any vertex cover `V'` upper-bounds the sum of correlations over all edges. -/
theorem sum_fermionicEdgeCorr_le_sum_siteCorr_of_isVertexCover (G : SimpleGraph V)
    [DecidableRel G.Adj] (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ)
    {V' : Finset V} (hV' : IsVertexCover G V') :
    ∑ e ∈ G.edgeFinset, fermionicEdgeCorr ρ e ≤ ∑ i ∈ V', fermionicSiteCorr G ρ i := by
  classical
  rw [sum_siteCorr_eq_filter_prod G ρ V',
    ← Finset.sum_fiberwise_of_maps_to (g := fun q : V × V ↦ s(q.1, q.2)) (t := G.edgeFinset)
      (fun q hq ↦ by simpa [SimpleGraph.mem_edgeFinset] using (Finset.mem_filter.mp hq).2)]
  refine Finset.sum_le_sum fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    rcases hV' u v huv with hu | hv
    · exact Finset.single_le_sum (a := (u, v)) (f := fun q : V × V ↦ fermionicPairCorr ρ q.1 q.2)
        (fun _ _ ↦ fermionicPairCorr_nonneg ρ _ _) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_univ _⟩, huv⟩, rfl⟩)
    · rw [fermionicEdgeCorr_mk, fermionicPairCorr_symm ρ u v]
      exact Finset.single_le_sum (a := (v, u)) (f := fun q : V × V ↦ fermionicPairCorr ρ q.1 q.2)
        (fun _ _ ↦ fermionicPairCorr_nonneg ρ _ _) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩, huv.symm⟩, Sym2.eq_swap⟩)
/-- Un-normalized vertex-cover correlation bound:
`∑_{e ∈ E} ‖ρ^e - σ_ρ^e‖₁ ≤ ∑_{i ∈ V'} (2^{4p} / 4) √(deg_G(i))`. -/
theorem sum_fermionicEdgeCorr_le_of_isVertexCover (G : SimpleGraph V) [DecidableRel G.Adj]
    {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hρ : IsFermionicState ρ)
    {V' : Finset V} (hV' : IsVertexCover G V') :
    ∑ e ∈ G.edgeFinset, fermionicEdgeCorr ρ e ≤
      ∑ i ∈ V', (2 : ℝ) ^ (4 * p) / 4 * Real.sqrt (G.degree i) :=
  (sum_fermionicEdgeCorr_le_sum_siteCorr_of_isVertexCover G ρ hV').trans
    (Finset.sum_le_sum fun i _ ↦ fermionicSiteCorr_le G hρ i)
/-- Vertex-cover upper bound on the edge-averaged correlation in terms of `Γ_i`. -/
theorem fermionicEdgeAvg_le_sum_siteCorr_of_isVertexCover (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) {V' : Finset V} (hV' : IsVertexCover G V') :
    fermionicEdgeAvg G ρ ≤ (G.edgeFinset.card : ℝ)⁻¹ * ∑ i ∈ V', fermionicSiteCorr G ρ i :=
  mul_le_mul_of_nonneg_left (sum_fermionicEdgeCorr_le_sum_siteCorr_of_isVertexCover G ρ hV')
    (by positivity)
/-- Vertex-cover monogamy bound on the uniform edge average of fermionic correlations. -/
theorem fermionic_monogamy_vertex_cover (G : SimpleGraph V) [DecidableRel G.Adj]
    {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hρ : IsFermionicState ρ)
    {V' : Finset V} (hV' : IsVertexCover G V') :
    fermionicEdgeAvg G ρ ≤
      ∑ i ∈ V', (2 : ℝ) ^ (4 * p) * Real.sqrt (G.degree i) / (4 * (G.edgeFinset.card : ℝ)) := by
  refine (mul_le_mul_of_nonneg_left (sum_fermionicEdgeCorr_le_of_isVertexCover G hρ hV')
    (by positivity)).trans_eq ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Monogamy bound on the edge average for any `c`-regular graph (`c > 0`, nonempty vertex set),
yielding `2^{4p} / (8 √c)` via the tightened Parseval site bound. -/
theorem fermionic_monogamy_regular (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    {c : ℕ} (hreg : G.IsRegularOfDegree c) (hc : 0 < c)
    {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hρ : IsFermionicState ρ) :
    fermionicEdgeAvg G ρ ≤ (2 : ℝ) ^ (4 * p) / (8 * Real.sqrt c) := by
  have h2E : (2 * G.edgeFinset.card : ℕ) = Fintype.card V * c := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simpa using Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hreg i
  have h2ER : 2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (c : ℝ) := by exact_mod_cast h2E
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  rw [fermionicEdgeAvg_eq_half_sum_siteCorr]
  calc (2 * (G.edgeFinset.card : ℝ))⁻¹ * ∑ i : V, fermionicSiteCorr G ρ i
      ≤ (2 * (G.edgeFinset.card : ℝ))⁻¹ *
          ∑ i : V, (2 : ℝ) ^ (4 * p) / 8 * Real.sqrt (G.degree i) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ fermionicSiteCorr_le_eighth G hρ i)
          (by positivity)
    _ = ((Fintype.card V : ℝ) * (c : ℝ))⁻¹ *
          ((Fintype.card V : ℝ) * ((2 : ℝ) ^ (4 * p) / 8 * Real.sqrt c)) := by
        rw [h2ER, Finset.sum_congr rfl fun i _ ↦ by rw [hreg i], Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
    _ = ((2 : ℝ) ^ (4 * p) / 8) * (Real.sqrt c / c) := by field_simp [hVpos.ne', hcpos.ne']
    _ = (2 : ℝ) ^ (4 * p) / (8 * Real.sqrt c) := by rw [sqrt_div_self_eq_inv_sqrt hcpos]; ring
/-- Monogamy bound on the edge average for the star graph on `N ≥ 2` vertices. -/
theorem fermionic_monogamy_star {N : ℕ} (hN : 2 ≤ N)
    {ρ : Matrix (FockConfig (Fin N) p) (FockConfig (Fin N) p) ℂ} (hρ : IsFermionicState ρ) :
    fermionicEdgeAvg (starGraph N) ρ ≤ (2 : ℝ) ^ (4 * p) / (4 * Real.sqrt ((N : ℝ) - 1)) := by
  let _ : NeZero N := ⟨by omega⟩
  have h := fermionic_monogamy_vertex_cover (starGraph N) hρ
    (starGraph_isVertexCover_singleton_zero (N := N))
  rw [Finset.sum_singleton, starGraph_degree_zero, starGraph_edgeFinset_card] at h
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hpos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  refine h.trans_eq ?_; rw [hcast, mul_div_mul_comm, sqrt_div_self_eq_inv_sqrt hpos]; ring
end MonogamyBounds

/-! ### Section 5: Suppression for Complete Bipartite Extendable States -/

section CompleteBipartiteSuppression
variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
private lemma complete_bipartite_suppression_card_odd {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂)
    (hV₁ : V₁.Nonempty) (hV₂ : V₂.Nonempty)
    {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hρ : IsFermionicState ρ)
    {ω : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ}
    (hω : ∀ i ∈ V₁, ∀ j ∈ V₂, ∀ (hij : i ≠ j), fermionicTwoSiteRdm ρ i j hij = ω) :
    Matrix.schattenNorm 1 (ω - twoSiteParityChannel ω) ≤
      ((oddSubsets p).card : ℝ) / Real.sqrt ((V₁.card : ℝ) * (V₂.card : ℝ)) := by
  have ⟨i₀, hi₀⟩ := hV₁; have ⟨j₀, hj₀⟩ := hV₂
  have hi₀j₀ : i₀ ≠ j₀ := fun h ↦ Finset.disjoint_left.mp hdisj hi₀ (h ▸ hj₀)
  obtain ⟨A, _, hAn, hAc, hAtr⟩ := exists_oddOdd_dual_op hρ i₀ j₀ hi₀j₀
  rw [fermionicTwoSiteRdm_parityChannel, hω i₀ hi₀ j₀ hj₀ hi₀j₀] at hAtr
  let c : Finset (Fin (2 * p)) → Finset (Fin (2 * p)) → ℂ :=
    fun J L ↦ majoranaCoeff A (pairFinsetEquiv p (J, L))
  have hGamma : ((V₁.card : ℝ) * (V₂.card : ℝ)) *
      Matrix.schattenNorm 1 (ω - twoSiteParityChannel ω) ≤
      ((oddSubsets p).card : ℝ) * Real.sqrt ((V₁.card : ℝ) * (V₂.card : ℝ)) := by
    have hsum : ((V₁.card : ℝ) * (V₂.card : ℝ)) *
        Matrix.schattenNorm 1 (ω - twoSiteParityChannel ω) =
        ∑ J ∈ oddSubsets p, ∑ L ∈ oddSubsets p, Complex.re ((c J L • (∑ i ∈ V₁, ∑ j ∈ V₂,
          majoranaMonomial (J.image (i, ·)) * majoranaMonomial (L.image (j, ·)))) * ρ).trace := by
      have h1 : ((V₁.card : ℝ) * (V₂.card : ℝ)) *
          Matrix.schattenNorm 1 (ω - twoSiteParityChannel ω) =
          ∑ i ∈ V₁, ∑ j ∈ V₂, Complex.re (A * twoSiteStarAlgEquiv p ω).trace := by
        simp [hAtr, mul_assoc]
      rw [h1, Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
        have hij : i ≠ j := fun h ↦ Finset.disjoint_left.mp hdisj hi (h ▸ hj)
        rw [← hω i hi j hj hij, re_trace_oddOdd_mul_rdm hAc ρ i j hij]]
      conv_lhs => rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      conv_lhs => rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Finset.smul_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, c]
    rw [hsum]
    have hle1 : ∑ J ∈ oddSubsets p, ∑ L ∈ oddSubsets p,
        Complex.re ((c J L • (∑ i ∈ V₁, ∑ j ∈ V₂,
          majoranaMonomial (J.image (i, ·)) * majoranaMonomial (L.image (j, ·)))) * ρ).trace ≤
        (∑ J ∈ oddSubsets p, ∑ L ∈ oddSubsets p, ‖c J L‖) *
          Real.sqrt ((V₁.card : ℝ) * (V₂.card : ℝ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun J hJ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun L hL ↦ ?_
      have hbop : ‖∑ i ∈ V₁, ∑ j ∈ V₂, majoranaMonomial (V := V) (p := p) (J.image (i, ·)) *
            majoranaMonomial (L.image (j, ·))‖ = Real.sqrt ((V₁.card : ℝ) * (V₂.card : ℝ)) :=
        l2_opNorm_eq_sqrt_of_mul_self (by positivity)
          (bipartite_conjTranspose_mul_self V₁ V₂
            (fun i ↦ majoranaMonomial (J.image (i, ·))) (fun j ↦ majoranaMonomial (L.image (j, ·)))
            (fun _ _ ↦ majoranaMonomial_conjTranspose_mul_self _)
            (fun _ _ ↦ majoranaMonomial_conjTranspose_mul_self _)
            (fun _ _ _ _ h ↦ siteImg_conjTranspose_anticomm h (Finset.mem_filter.mp hJ).2)
            (fun _ _ _ _ h ↦ siteImg_conjTranspose_anticomm h (Finset.mem_filter.mp hL).2))
      calc Complex.re _ ≤ |Complex.re _| := le_abs_self _
        _ ≤ ‖c J L • (∑ i ∈ V₁, ∑ j ∈ V₂, majoranaMonomial (J.image (i, ·)) *
              majoranaMonomial (L.image (j, ·)))‖ * Matrix.schattenNorm 1 ρ :=
            re_trace_mul_le_opNorm_mul_schattenNorm_one _ _
        _ = ‖c J L‖ * Real.sqrt ((V₁.card : ℝ) * (V₂.card : ℝ)) := by
            rw [schattenNorm_one_of_isDensityMatrix hρ.1, mul_one, norm_smul, hbop]
    have hcs : ∑ J ∈ oddSubsets p, ∑ L ∈ oddSubsets p, ‖c J L‖ ≤ ((oddSubsets p).card : ℝ) := by
      simpa using sum_oddOdd_le_card_mul_sqrt (fun J L ↦ ‖c J L‖)
        (fun _ _ _ _ ↦ norm_nonneg _) zero_le_one (sum_sq_norm_oddOdd_le_one hAn)
    exact hle1.trans (mul_le_mul_of_nonneg_right hcs (Real.sqrt_nonneg _))
  have hprod_pos : (0 : ℝ) < (V₁.card : ℝ) * (V₂.card : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hV₁))
      (Nat.cast_pos.mpr (Finset.card_pos.mpr hV₂))
  refine ((le_div_iff₀' hprod_pos).mpr hGamma).trans_eq ?_
  rw [mul_div_assoc, sqrt_div_self_eq_inv_sqrt hprod_pos]; ring
/-- When `p = 0`, any bipartite-extendable two-site marginal is `twoSiteParityChannel`-invariant. -/
theorem fermionic_complete_bipartite_suppression_zero {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂)
    (hV₁ : V₁.Nonempty) (hV₂ : V₂.Nonempty)
    {ρ : Matrix (FockConfig V 0) (FockConfig V 0) ℂ} (hρ : IsFermionicState ρ)
    {ω : Matrix (SiteConfig 0 × SiteConfig 0) (SiteConfig 0 × SiteConfig 0) ℂ}
    (hω : ∀ i ∈ V₁, ∀ j ∈ V₂, ∀ (hij : i ≠ j), fermionicTwoSiteRdm ρ i j hij = ω) :
    Matrix.schattenNorm 1 (ω - twoSiteParityChannel ω) = 0 := by
  have hle := complete_bipartite_suppression_card_odd hdisj hV₁ hV₂ hρ hω
  rw [oddSubsets_zero, Finset.card_empty, Nat.cast_zero, zero_div] at hle
  exact le_antisymm hle (Matrix.schattenNorm_nonneg 1 _)
/-- Tightened Parseval bound on anti-symmetric correlations of a bipartite-extendable fermionic
two-site marginal: `‖ω - Ξ(ω)‖₁ ≤ 2^{2p} / (2 √(|V₁||V₂|))`. -/
theorem fermionic_complete_bipartite_suppression_parseval {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hV₁ : V₁.Nonempty) (hV₂ : V₂.Nonempty)
    {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hρ : IsFermionicState ρ)
    {ω : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ}
    (hω : ∀ i ∈ V₁, ∀ j ∈ V₂, ∀ (hij : i ≠ j), fermionicTwoSiteRdm ρ i j hij = ω) :
    Matrix.schattenNorm 1 (ω - twoSiteParityChannel ω) ≤
      (2 : ℝ) ^ (2 * p) / (2 * Real.sqrt ((V₁.card : ℝ) * (V₂.card : ℝ))) := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [fermionic_complete_bipartite_suppression_zero hdisj hV₁ hV₂ hρ hω]; positivity
  · exact (complete_bipartite_suppression_card_odd hdisj hV₁ hV₂ hρ hω).trans_eq <| by
      rw [card_oddSubsets_real p (Nat.pos_of_ne_zero hp), div_div]
/-- Suppression of anti-symmetric correlations for a fermionic state with identical two-site
marginals `ω` across a complete bipartite graph `(V₁, V₂)`:
`‖ω - Ξ(ω)‖₁ ≤ 2^{4p} / (4 √(|V₁||V₂|))`. -/
theorem fermionic_complete_bipartite_suppression {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂)
    (hV₁ : V₁.Nonempty) (hV₂ : V₂.Nonempty)
    {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hρ : IsFermionicState ρ)
    {ω : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ}
    (hω : ∀ i ∈ V₁, ∀ j ∈ V₂, ∀ (hij : i ≠ j), fermionicTwoSiteRdm ρ i j hij = ω) :
    Matrix.schattenNorm 1 (ω - twoSiteParityChannel ω) ≤
      (2 : ℝ) ^ (4 * p) / (4 * Real.sqrt ((V₁.card : ℝ) * (V₂.card : ℝ))) := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [fermionic_complete_bipartite_suppression_zero hdisj hV₁ hV₂ hρ hω]; positivity
  · refine (fermionic_complete_bipartite_suppression_parseval hdisj hV₁ hV₂ hρ hω).trans ?_
    have hle : (2 : ℝ) ^ (2 * p) * 2 ≤ (2 : ℝ) ^ (4 * p) := by
      simpa [pow_succ] using (pow_le_pow_right₀ (by norm_num) (by omega) :
        (2 : ℝ) ^ (2 * p + 1) ≤ (2 : ℝ) ^ (4 * p))
    rw [show (2 : ℝ) ^ (2 * p) / (2 * Real.sqrt ((V₁.card : ℝ) * (V₂.card : ℝ))) =
        (2 : ℝ) ^ (2 * p) * 2 / (4 * Real.sqrt ((V₁.card : ℝ) * (V₂.card : ℝ))) by ring]
    exact div_le_div_of_nonneg_right hle (by positivity)
/-- Pairwise statement of complete-bipartite suppression: for every `i ∈ V₁` and `j ∈ V₂`,
`‖ρ^{i,j} - σ_ρ^{i,j}‖₁ = ‖ω - Ξ(ω)‖₁ ≤ 2^{4p} / (4 √(|V₁||V₂|))`. -/
theorem fermionic_complete_bipartite_suppression_pair {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂)
    (hV₁ : V₁.Nonempty) (hV₂ : V₂.Nonempty)
    {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hρ : IsFermionicState ρ)
    {ω : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ}
    (hω : ∀ i ∈ V₁, ∀ j ∈ V₂, ∀ (hij : i ≠ j), fermionicTwoSiteRdm ρ i j hij = ω)
    {i j : V} (hi : i ∈ V₁) (hj : j ∈ V₂) :
    let hij : i ≠ j := fun h ↦ Finset.disjoint_left.mp hdisj hi (h ▸ hj)
    Matrix.schattenNorm 1
        (fermionicTwoSiteRdm ρ i j hij - fermionicTwoSiteRdm (parityChannel ρ) i j hij) =
        Matrix.schattenNorm 1 (ω - twoSiteParityChannel ω) ∧
      Matrix.schattenNorm 1 (ω - twoSiteParityChannel ω) ≤
        (2 : ℝ) ^ (4 * p) / (4 * Real.sqrt ((V₁.card : ℝ) * (V₂.card : ℝ))) :=
  ⟨by rw [fermionicTwoSiteRdm_parityChannel, hω i hi j hj],
    fermionic_complete_bipartite_suppression hdisj hV₁ hV₂ hρ hω⟩
end CompleteBipartiteSuppression

/-! ### Section 6: Optimality of System-Size Scaling -/

section OptimalityWitness
variable {V : Type*} [Fintype V] [LinearOrder V]
/-- Optimality-witness fermionic state for `p = 1` mode per site on disjoint subsets `V₁, V₂`:
`ρ = 2^{-|V|} ((√(|V₁||V₂|))⁻¹ ∑_{j ∈ V₁, k ∈ V₂} i m_j^0 m_k^1 + 1)`. -/
def optimalityState (V₁ V₂ : Finset V) : Matrix (FockConfig V 1) (FockConfig V 1) ℂ :=
  ((2 ^ Fintype.card V : ℂ)⁻¹) •
    ((((Real.sqrt ((V₁.card : ℝ) * (V₂.card : ℝ)))⁻¹ : ℝ) : ℂ) • Complex.I •
      (∑ j ∈ V₁, ∑ k ∈ V₂, majoranaOp (p := 1) j 0 * majoranaOp (p := 1) k 1) + 1)
private lemma majoranaMonomial_singleton {p : ℕ} (j : V) (γ : Fin (2 * p)) :
    majoranaMonomial (V := V) (p := p) (({γ} : Finset (Fin (2 * p))).image (j, ·)) =
      majoranaOp j γ := by
  have hlen : (lexList (({γ} : Finset (Fin (2 * p))).image (j, ·))).length = 1 := by
    rw [length_lexList, Finset.image_singleton, Finset.card_singleton]
  rcases List.length_eq_one_iff.mp hlen with ⟨a, ha⟩
  have hmem : a = (j, γ) := by
    simpa using (mem_lexList (I := ({γ} : Finset (Fin (2 * p))).image (j, ·)) (a := a)).mp
      (ha.symm ▸ List.mem_singleton_self a)
  rw [majoranaMonomial_eq, ha, hmem, majoranaProd_cons, majoranaProd_nil, Matrix.mul_one]
private lemma majoranaMonomial_empty_eq_one {p : ℕ} :
    majoranaMonomial (V := V) (p := p) ∅ = 1 := by
  rw [majoranaMonomial_eq, List.eq_nil_of_length_eq_zero
    (l := lexList (∅ : Finset (V × Fin (2 * p)))) (by rw [length_lexList]; rfl), majoranaProd_nil]
private lemma posSemidef_add_one_of_herm_sq {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hH : Xᴴ = X) (h2 : X * X = 1) : (X + 1).PosSemidef := by
  have hsq : (X + 1)ᴴ * (X + 1) = (2 : ℂ) • (X + 1) := by
    rw [Matrix.conjTranspose_add, hH, Matrix.conjTranspose_one, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, h2, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      two_smul]; abel
  rw [show X + 1 = (1 / 2 : ℝ) • ((X + 1)ᴴ * (X + 1)) by
    rw [hsq, ← algebraMap_smul ℂ (1 / 2 : ℝ), smul_smul]; norm_num]
  exact (Matrix.posSemidef_conjTranspose_mul_self (X + 1)).smul (by norm_num)
/-- For disjoint `V₁, V₂ ⊆ V`, `optimalityState V₁ V₂` is a valid physical fermionic state. -/
theorem optimalityState_isFermionicState {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) :
    IsFermionicState (optimalityState V₁ V₂) := by
  let M : Matrix (FockConfig V 1) (FockConfig V 1) ℂ :=
    ∑ j ∈ V₁, ∑ k ∈ V₂, majoranaOp (p := 1) j 0 * majoranaOp (p := 1) k 1
  let c : ℝ := (Real.sqrt ((V₁.card : ℝ) * (V₂.card : ℝ)))⁻¹
  let X : Matrix (FockConfig V 1) (FockConfig V 1) ℂ := (c : ℂ) • Complex.I • M
  have hMdag : Mᴴ = -M := by
    simp only [M, Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Matrix.conjTranspose_mul, (majoranaOp_isHermitian _ _).eq, (majoranaOp_isHermitian _ _).eq]
    exact eq_neg_of_add_eq_zero_right (majoranaOp_anticommute fun h ↦
      Finset.disjoint_left.mp hdisj hj ((Prod.mk.inj h).1 ▸ hk))
  have hXH : Xᴴ = X := by simp [X, hMdag, Complex.conj_I, smul_neg, neg_smul]
  have hposX1 : (X + 1).PosSemidef := by
    by_cases hne : V₁.Nonempty ∧ V₂.Nonempty
    · have hM2 : Mᴴ * M = (((V₁.card : ℝ) * (V₂.card : ℝ) : ℝ) : ℂ) • 1 :=
        bipartite_conjTranspose_mul_self V₁ V₂ (fun j ↦ majoranaOp (p := 1) j 0)
          (fun k ↦ majoranaOp (p := 1) k 1)
          (fun _ _ ↦ by rw [(majoranaOp_isHermitian _ _).eq, majoranaOp_mul_self])
          (fun _ _ ↦ by rw [(majoranaOp_isHermitian _ _).eq, majoranaOp_mul_self])
          (fun _ _ _ _ h ↦ by rw [(majoranaOp_isHermitian _ _).eq, (majoranaOp_isHermitian _ _).eq]
                              exact majoranaOp_anticommute fun hc ↦ h (Prod.mk.inj hc).1)
          (fun _ _ _ _ h ↦ by rw [(majoranaOp_isHermitian _ _).eq, (majoranaOp_isHermitian _ _).eq]
                              exact majoranaOp_anticommute fun hc ↦ h (Prod.mk.inj hc).1)
      have hpos : (0 : ℝ) < (V₁.card : ℝ) * (V₂.card : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hne.1))
          (Nat.cast_pos.mpr (Finset.card_pos.mpr hne.2))
      have hc2 : c * c * ((V₁.card : ℝ) * (V₂.card : ℝ)) = 1 := by
        dsimp only [c]; rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      refine posSemidef_add_one_of_herm_sq hXH ?_
      calc X * X = Xᴴ * X := by rw [hXH]
        _ = (((c : ℂ) * (-Complex.I)) * ((c : ℂ) * Complex.I)) • (Mᴴ * M) := by
            simp only [X, smul_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
              star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]; congr 1; ring
        _ = 1 := by
            rw [hM2, smul_smul, show ((c : ℂ) * (-Complex.I)) * ((c : ℂ) * Complex.I) *
                (((V₁.card : ℝ) * (V₂.card : ℝ) : ℝ) : ℂ) = 1 by
              calc _ = (c : ℂ) * (c : ℂ) * (((V₁.card : ℝ) * (V₂.card : ℝ) : ℝ) : ℂ) *
                    (-(Complex.I * Complex.I)) := by ring
                _ = 1 := by rw [Complex.I_mul_I, neg_neg, mul_one]; exact_mod_cast hc2, one_smul]
    · rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hne
      have hM0 : M = 0 := by rcases hne with rfl | rfl <;> simp [M]
      rw [show X = 0 by simp [X, hM0], zero_add]; exact Matrix.PosSemidef.one
  have htr : (optimalityState V₁ V₂).trace = 1 := by
    have hMtr : M.trace = 0 := by
      rw [Matrix.trace_sum]; refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Matrix.trace_sum]; refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hanti := eq_neg_of_add_eq_zero_left (majoranaOp_anticommute (V := V) (p := 1)
        (j := j) (k := k) (γ := 0) (δ := 1) fun h ↦
          Finset.disjoint_left.mp hdisj hj ((Prod.mk.inj h).1 ▸ hk))
      have ht : (majoranaOp (p := 1) j 0 * majoranaOp k 1).trace =
          -(majoranaOp (p := 1) j 0 * majoranaOp k 1).trace := by
        conv_lhs => rw [hanti]; rw [Matrix.trace_neg, Matrix.trace_mul_comm]
      exact (mul_eq_zero.mp (show (2 : ℂ) * _ = 0 by linear_combination ht)).resolve_left
        two_ne_zero
    change (((2 ^ Fintype.card V : ℂ)⁻¹) • (X + 1)).trace = 1
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hMtr,
      smul_zero, smul_zero, zero_add, Matrix.trace_one, card_fockConfig, one_mul, smul_eq_mul]
    push_cast; exact inv_mul_cancel₀ (by positivity : (2 ^ Fintype.card V : ℂ) ≠ 0)
  have hpos : (optimalityState V₁ V₂).PosSemidef := by
    change (((2 ^ Fintype.card V : ℂ)⁻¹) • (X + 1)).PosSemidef
    rw [show ((2 ^ Fintype.card V : ℂ)⁻¹) • (X + 1) = ((2 ^ Fintype.card V : ℝ)⁻¹) • (X + 1) by
      rw [← algebraMap_smul ℂ ((2 ^ Fintype.card V : ℝ)⁻¹)]; push_cast; rfl]
    exact hposX1.smul (by positivity)
  have hcomm : Commute (optimalityState V₁ V₂) totalParity := by
    have hpair : ∀ j k : V,
        Commute (majoranaOp (V := V) (p := 1) j 0 * majoranaOp k 1) totalParity := fun j k ↦ by
      have hconj : totalParity * (majoranaOp (V := V) (p := 1) j 0 * majoranaOp k 1) *
          totalParity = majoranaOp j 0 * majoranaOp k 1 := by
        calc _ = (totalParity * majoranaOp j 0 * totalParity) *
              (totalParity * majoranaOp k 1 * totalParity) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc totalParity totalParity, totalParity_mul_self,
                  Matrix.one_mul]
          _ = _ := by rw [totalParity_conj_majoranaOp, totalParity_conj_majoranaOp, neg_mul_neg]
      change (majoranaOp j 0 * majoranaOp k 1) * totalParity =
        totalParity * (majoranaOp j 0 * majoranaOp k 1)
      conv_rhs => rw [← hconj]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, totalParity_mul_self, Matrix.one_mul]
    exact ((((Commute.sum_left _ _ _ fun j _ ↦ Commute.sum_left _ _ _ fun k _ ↦
      hpair j k).smul_left _).smul_left _).add_left (Commute.one_left _)).smul_left _
  exact ⟨Matrix.isDensityMatrix_iff.mpr ⟨hpos, htr⟩, hcomm⟩
/-- Exact two-site reduced density matrix of `optimalityState V₁ V₂` on any pair `(j, k)` with
`j ∈ V₁` and `k ∈ V₂`. -/
theorem fermionicTwoSiteRdm_optimalityState {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂)
    {j k : V} (hj : j ∈ V₁) (hk : k ∈ V₂) :
    fermionicTwoSiteRdm (optimalityState V₁ V₂) j k
      (fun h ↦ Finset.disjoint_left.mp hdisj hj (h ▸ hk)) =
      (1 / 4 : ℂ) •
        ((((Real.sqrt ((V₁.card : ℝ) * (V₂.card : ℝ)))⁻¹ : ℝ) : ℂ) • Complex.I •
          (twoSiteMajorana0 (p := 1) 0 * twoSiteMajorana1 (p := 1) 1) + 1) := by
  have hjk : j ≠ k := fun h ↦ Finset.disjoint_left.mp hdisj hj (h ▸ hk)
  let c : ℂ := (((Real.sqrt ((V₁.card : ℝ) * (V₂.card : ℝ)))⁻¹ : ℝ) : ℂ) * Complex.I
  let R : Matrix (SiteConfig 1 × SiteConfig 1) (SiteConfig 1 × SiteConfig 1) ℂ :=
    (1 / 4 : ℂ) • (c • (twoSiteMajorana0 (p := 1) 0 * twoSiteMajorana1 (p := 1) 1) + 1)
  rw [show (1 / 4 : ℂ) • ((((Real.sqrt ((V₁.card : ℝ) * (V₂.card : ℝ)))⁻¹ : ℝ) : ℂ) •
    Complex.I • (twoSiteMajorana0 (p := 1) 0 * twoSiteMajorana1 (p := 1) 1) + 1) = R by
      simp only [R, c, smul_smul]]
  refine twoSiteStarAlgEquiv_injective 1 (eq_of_trace_mul_pairMonomial fun J L ↦ ?_)
  have heR : twoSiteStarAlgEquiv 1 R =
      (1 / 4 : ℂ) • (c • majoranaMonomial (pairFinsetEquiv 1 ({0}, {1})) +
        majoranaMonomial (pairFinsetEquiv 1 (∅, ∅))) := by
    rw [show pairFinsetEquiv 1 (∅, ∅) = ∅ by simp [pairFinsetEquiv], majoranaMonomial_empty_eq_one,
      majoranaMonomial_pairFinsetEquiv, majoranaMonomial_singleton, majoranaMonomial_singleton]
    simp only [R, map_smul, map_add, map_one, map_mul]
    change (1 / 4 : ℂ) • (c • (fermionicTwoSiteLift _ _ _ (twoSiteMajorana0 0) *
      fermionicTwoSiteLift _ _ _ (twoSiteMajorana1 1)) + 1) = _
    rw [fermionicTwoSiteLift_twoSiteMajorana0, fermionicTwoSiteLift_twoSiteMajorana1]
  have hRHS : (twoSiteStarAlgEquiv 1 R * majoranaMonomial (pairFinsetEquiv 1 (J, L))).trace =
      if J = ∅ ∧ L = ∅ then 1 else if J = {0} ∧ L = {1} then -c else 0 := by
    rw [heR, Matrix.trace_mul_comm]
    conv_lhs => rw [majoranaMonomial_eq_smul_conjTranspose (pairFinsetEquiv 1 (J, L))]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
      trace_conjTranspose_majoranaMonomial_mul, trace_conjTranspose_majoranaMonomial_mul]
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, smul_eq_mul, Fintype.card_fin, one_mul]
    by_cases h0 : J = ∅ ∧ L = ∅
    · rcases h0 with ⟨rfl, rfl⟩
      have hc0 : (pairFinsetEquiv 1 (∅, ∅)).card = 0 := by simp [pairFinsetEquiv]
      simp [hc0]; norm_num
    · by_cases h1 : J = {0} ∧ L = {1}
      · rcases h1 with ⟨rfl, rfl⟩
        have hc2 : (pairFinsetEquiv 1 ({0}, {1})).card = 2 := by simp [pairFinsetEquiv]
        simp [hc2]; ring
      · simp [h0, h1]
  have htr_pair : ∀ j' ∈ V₁, ∀ k' ∈ V₂,
      (majoranaOp (V := V) (p := 1) j' 0 * majoranaOp k' 1 *
        (majoranaMonomial (J.image (j, ·)) * majoranaMonomial (L.image (k, ·)))).trace =
        if j' = j ∧ k' = k ∧ J = {0} ∧ L = {1} then -(2 ^ Fintype.card V : ℂ) else 0 := by
    intro j' hj' k' hk'
    have hj'k' : j' ≠ k' := fun h ↦ Finset.disjoint_left.mp hdisj hj' (h ▸ hk')
    let I₁ : Finset (V × Fin (2 * 1)) :=
      ({0} : Finset (Fin (2 * 1))).image (j', ·) ∪ ({1} : Finset (Fin (2 * 1))).image (k', ·)
    let I₂ : Finset (V × Fin (2 * 1)) := J.image (j, ·) ∪ L.image (k, ·)
    have hIiff : I₁ = I₂ ↔ j' = j ∧ k' = k ∧ J = {0} ∧ L = {1} := by
      refine ⟨fun hset ↦ ?_, by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩
      have hj'm : (j', (0 : Fin (2 * 1))) ∈ I₂ := by rw [← hset]; simp [I₁]
      have hk'm : (k', (1 : Fin (2 * 1))) ∈ I₂ := by rw [← hset]; simp [I₁]
      simp only [I₂, Finset.mem_union, Finset.mem_image, Prod.mk.injEq] at hj'm hk'm
      have hjj' : j' = j := hj'm.elim (fun ⟨_, _, h, _⟩ ↦ h.symm)
        fun ⟨_, _, h, _⟩ ↦ absurd (h ▸ hj') (Finset.disjoint_right.mp hdisj hk)
      have hkk' : k' = k := hk'm.elim (fun ⟨_, _, h, _⟩ ↦ absurd (h ▸ hk')
        (Finset.disjoint_left.mp hdisj hj)) fun ⟨_, _, h, _⟩ ↦ h.symm
      subst hjj'; subst hkk'
      have hJ : J = {0} := by
        ext γ; rw [show γ ∈ J ↔ (j', γ) ∈ I₂ by simp [I₂, hj'k'.symm], ← hset]; simp [I₁, hj'k']
      have hL : L = {1} := by
        ext γ; rw [show γ ∈ L ↔ (k', γ) ∈ I₂ by simp [I₂, hj'k'], ← hset]; simp [I₁, hj'k'.symm]
      exact ⟨rfl, rfl, hJ, hL⟩
    rw [← majoranaMonomial_singleton j' 0, ← majoranaMonomial_singleton k' 1,
      siteImg_mul_eq_smul_union hj'k', siteImg_mul_eq_smul_union hjk, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    conv_lhs => rw [majoranaMonomial_eq_smul_conjTranspose I₁]
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_conjTranspose_majoranaMonomial_mul]
    by_cases hI : I₁ = I₂
    · rcases hIiff.mp hI with ⟨rfl, rfl, rfl, rfl⟩
      have hcard : I₁.card = 2 := by
        rw [show I₁ = {(j', (0 : Fin (2 * 1))), (k', 1)} by ext x; simp [I₁],
          Finset.card_pair fun h ↦ hj'k' (Prod.mk.inj h).1]
      simp only [show (({0} : Finset (Fin (2 * 1))).image (j', ·) ∪
          ({1} : Finset (Fin (2 * 1))).image (k', ·)) = I₁ from rfl,
        ite_true, and_self, hcard, Finset.card_singleton, one_mul]
      split_ifs <;> norm_num
    · have hId : I₁ ≠ J.image (j, ·) ∪ L.image (k, ·) := hI
      simp [hId, mt hIiff.mpr hI]
  rw [hRHS, Matrix.trace_mul_comm, trace_majoranaMonomial_mul_rdm, Matrix.trace_mul_comm]
  let S := majoranaMonomial (V := V) (p := 1) (J.image (j, ·)) * majoranaMonomial (L.image (k, ·))
  change (optimalityState V₁ V₂ * S).trace = _
  rw [optimalityState, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Finset.sum_mul, Matrix.trace_sum]
  have htrS : S.trace = if J = ∅ ∧ L = ∅ then (2 ^ Fintype.card V : ℂ) else 0 := by
    dsimp only [S]
    rw [siteImg_mul_eq_smul_union (p := 1) hjk J L, Matrix.trace_smul, smul_eq_mul,
      trace_majoranaMonomial, one_mul]
    have hiff : J.image (j, ·) ∪ L.image (k, ·) = ∅ ↔ J = ∅ ∧ L = ∅ := by
      simp [Finset.union_eq_empty, Finset.image_eq_empty]
    by_cases h0 : J = ∅ ∧ L = ∅
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · simp [h0, hiff]
  have htrM : ∑ j' ∈ V₁, ((∑ k' ∈ V₂, majoranaOp (p := 1) j' 0 * majoranaOp k' 1) * S).trace =
      if J = {0} ∧ L = {1} then -(2 ^ Fintype.card V : ℂ) else 0 := by
    have h1 : ∀ j' ∈ V₁, ((∑ k' ∈ V₂, majoranaOp (p := 1) j' 0 * majoranaOp k' 1) * S).trace =
        if j' = j ∧ J = {0} ∧ L = {1} then -(2 ^ Fintype.card V : ℂ) else 0 := fun j' hj' ↦ by
      rw [Finset.sum_mul, Matrix.trace_sum,
        Finset.sum_congr rfl fun k' hk' ↦ htr_pair j' hj' k' hk']
      by_cases hjj' : j' = j ∧ J = {0} ∧ L = {1}
      · rcases hjj' with ⟨rfl, rfl, rfl⟩; simp [hk]
      · simp only [hjj', ite_false]; exact Finset.sum_eq_zero fun k' _ ↦ by
          have : ¬(j' = j ∧ k' = k ∧ J = {0} ∧ L = {1}) := fun h ↦ hjj' ⟨h.1, h.2.2⟩
          simp [this]
    rw [Finset.sum_congr rfl h1]
    by_cases h10 : J = {0} ∧ L = {1}
    · rcases h10 with ⟨rfl, rfl⟩; simp [hj]
    · simp only [h10, ite_false, and_false, Finset.sum_const_zero]
  rw [htrM, htrS, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hD : (2 ^ Fintype.card V : ℂ) ≠ 0 := by positivity
  by_cases h0 : J = ∅ ∧ L = ∅
  · rcases h0 with ⟨rfl, rfl⟩; simp [hD]
  · by_cases h10 : J = {0} ∧ L = {1}
    · rcases h10 with ⟨rfl, rfl⟩
      have hne : ¬(({0} : Finset (Fin (2 * 1))) = ∅ ∧ ({1} : Finset (Fin (2 * 1))) = ∅) := by decide
      simp only [hne, ite_false, and_self, ite_true, add_zero]
      dsimp only [c]
      linear_combination -((((Real.sqrt ((V₁.card : ℝ) * (V₂.card : ℝ)))⁻¹ : ℝ) : ℂ) *
        Complex.I) * inv_mul_cancel₀ hD
    · simp [h0, h10]

/-- Applying `twoSiteParityChannel` to the two-site RDM of `optimalityState V₁ V₂` yields the
maximally mixed two-site state `(1/4) • 1`. -/
theorem twoSiteParityChannel_fermionicTwoSiteRdm_optimalityState {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) {j k : V} (hj : j ∈ V₁) (hk : k ∈ V₂) :
    twoSiteParityChannel (fermionicTwoSiteRdm (optimalityState V₁ V₂) j k
      (fun h ↦ Finset.disjoint_left.mp hdisj hj (h ▸ hk))) = (1 / 4 : ℂ) • 1 := by
  rw [fermionicTwoSiteRdm_optimalityState hdisj hj hk]
  refine twoSiteStarAlgEquiv_injective 1 ?_
  rw [show twoSiteStarAlgEquiv 1 (twoSiteParityChannel _) = parityChannel (twoSiteStarAlgEquiv 1 _)
      from (parityChannel_fermionicTwoSiteLift 0 1 fin_two_zero_ne_one _).symm,
    map_smul, map_add, map_smul, map_smul, map_mul, map_one]
  have hpadd : ∀ X Y : Matrix (FockConfig (Fin 2) 1) _ ℂ,
      parityChannel (X + Y) = parityChannel X + parityChannel Y := fun _ _ ↦ by
    ext x y; simp only [parityChannel_apply, Matrix.add_apply, mul_add]
  have hp1 : parityChannel (1 : Matrix (FockConfig (Fin 2) 1) _ ℂ) = 1 := by
    rw [← majoranaMonomial_empty_eq_one, parityChannel_majoranaMonomial]; simp
  have hp01 : parityChannel (twoSiteStarAlgEquiv 1 (twoSiteMajorana0 (p := 1) 0) *
      twoSiteStarAlgEquiv 1 (twoSiteMajorana1 (p := 1) 1)) = 0 := by
    have hm : twoSiteStarAlgEquiv 1 (twoSiteMajorana0 (p := 1) 0) *
        twoSiteStarAlgEquiv 1 (twoSiteMajorana1 (p := 1) 1) =
        majoranaMonomial (pairFinsetEquiv 1 ({0}, {1})) := by
      rw [majoranaMonomial_pairFinsetEquiv, majoranaMonomial_singleton, majoranaMonomial_singleton]
      exact congrArg₂ (· * ·) (fermionicTwoSiteLift_twoSiteMajorana0 0 1 fin_two_zero_ne_one 0)
        (fermionicTwoSiteLift_twoSiteMajorana1 0 1 fin_two_zero_ne_one 1)
    rw [hm, parityChannel_majoranaMonomial]
    have hnot : ¬∀ t : Fin 2, Even ((pairFinsetEquiv 1 ({0}, {1})).filter (·.1 = t)).card :=
      fun h ↦ by have h0 := h 0; rw [pairFinsetEquiv_filter_card] at h0; simp at h0
    simp [hnot]
  rw [parityChannel_smul, hpadd, parityChannel_smul, parityChannel_smul, hp01, hp1,
    smul_zero, smul_zero, zero_add, map_smul, map_one]

/-- The anti-symmetric two-site correlation of `optimalityState V₁ V₂` on any pair
`(j, k) ∈ V₁ × V₂` equals `1 / √(|V₁||V₂|)`. -/
theorem optimalityState_twoSite_dist {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂)
    {j k : V} (hj : j ∈ V₁) (hk : k ∈ V₂) :
    let hjk : j ≠ k := fun h ↦ Finset.disjoint_left.mp hdisj hj (h ▸ hk)
    Matrix.schattenNorm 1
      (fermionicTwoSiteRdm (optimalityState V₁ V₂) j k hjk -
        fermionicTwoSiteRdm (parityChannel (optimalityState V₁ V₂)) j k hjk) =
      1 / Real.sqrt ((V₁.card : ℝ) * (V₂.card : ℝ)) := by
  intro hjk
  rw [fermionicTwoSiteRdm_parityChannel,
    twoSiteParityChannel_fermionicTwoSiteRdm_optimalityState hdisj hj hk,
    fermionicTwoSiteRdm_optimalityState hdisj hj hk, smul_add, add_sub_cancel_right,
    smul_smul, smul_smul, mul_assoc, Matrix.schattenNorm_smul zero_lt_one]
  let U : Matrix (SiteConfig 1 × SiteConfig 1) (SiteConfig 1 × SiteConfig 1) ℂ :=
    twoSiteMajorana0 (p := 1) 0 * twoSiteMajorana1 (p := 1) 1
  have hUmem : U ∈ Matrix.unitaryGroup (SiteConfig 1 × SiteConfig 1) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; refine twoSiteStarAlgEquiv_injective 1 ?_
    rw [map_mul, map_star, map_one, map_mul]
    change (fermionicTwoSiteLift _ _ _ (twoSiteMajorana0 0) *
        fermionicTwoSiteLift _ _ _ (twoSiteMajorana1 1)) *
      star (fermionicTwoSiteLift _ _ _ (twoSiteMajorana0 0) *
        fermionicTwoSiteLift _ _ _ (twoSiteMajorana1 1)) = 1
    rw [fermionicTwoSiteLift_twoSiteMajorana0, fermionicTwoSiteLift_twoSiteMajorana1,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, (majoranaOp_isHermitian _ _).eq,
      (majoranaOp_isHermitian _ _).eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (majoranaOp (V := Fin 2) (p := 1) 1 1), majoranaOp_mul_self,
      Matrix.one_mul, majoranaOp_mul_self]
  have hUnorm1 : Matrix.schattenNorm 1 U = 4 := by
    have h1 : Matrix.schattenNorm 1 U = Matrix.schattenNorm 1
        (1 : Matrix (SiteConfig 1 × SiteConfig 1) (SiteConfig 1 × SiteConfig 1) ℂ) := by
      simpa using Matrix.schattenNorm_mul_unitary 1
        (1 : Matrix (SiteConfig 1 × SiteConfig 1) (SiteConfig 1 × SiteConfig 1) ℂ) ⟨U, hUmem⟩
    rw [h1, schattenNorm_one_eq_re_trace_of_posSemidef Matrix.PosSemidef.one, Matrix.trace_one,
      Fintype.card_prod, card_siteConfig]; norm_num
  rw [hUnorm1, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]; ring

/-- Choosing `V₁ = {0}` and `V₂ = univ \ {0}` in `optimalityState` saturates the `1 / √(N - 1)`
scaling of the site-average monogamy bound on the star graph `starGraph N` (`N ≥ 2`). -/
theorem optimalityState_star_avg {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    ((starGraph N).degree 0 : ℝ)⁻¹ *
      fermionicSiteCorr (starGraph N)
        (optimalityState ({0} : Finset (Fin N)) (Finset.univ.erase 0)) 0 =
      1 / Real.sqrt ((N : ℝ) - 1) := by
  have hdisj : Disjoint ({0} : Finset (Fin N)) (Finset.univ.erase 0) := by simp
  have hnb : (starGraph N).neighborFinset 0 = Finset.univ.erase (0 : Fin N) := by
    ext j; simp [SimpleGraph.mem_neighborFinset, starGraph_adj_iff, Fin.val_eq_zero_iff]
  have hcard2 : (Finset.univ.erase (0 : Fin N)).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hpos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [fermionicSiteCorr, hnb, starGraph_degree_zero,
    Finset.sum_congr rfl fun j hj ↦ by
      rw [fermionicPairCorr_of_ne _ (Finset.mem_erase.mp hj).1.symm,
        optimalityState_twoSite_dist hdisj (Finset.mem_singleton_self 0) hj,
        Finset.card_singleton, Nat.cast_one, one_mul, hcard2, hcast],
    Finset.sum_const, nsmul_eq_mul, hcard2, hcast]
  field_simp [hpos.ne']

/-- The edge average of `optimalityState {0} (univ \ {0})` on `starGraph N` (`N ≥ 2`) also equals
`1 / √(N - 1)`. -/
theorem optimalityState_star_edgeAvg {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    fermionicEdgeAvg (starGraph N)
      (optimalityState ({0} : Finset (Fin N)) (Finset.univ.erase 0)) =
      1 / Real.sqrt ((N : ℝ) - 1) := by
  have hnb : (starGraph N).neighborFinset 0 = Finset.univ.erase (0 : Fin N) := by
    ext j; simp [SimpleGraph.mem_neighborFinset, starGraph_adj_iff, Fin.val_eq_zero_iff]
  have himg : (Finset.univ.erase (0 : Fin N)).image (fun j : Fin N ↦ s((0 : Fin N), j)) =
      (starGraph N).edgeFinset := by
    ext e; induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, starGraph_adj_iff, ne_eq,
        Fin.val_eq_zero_iff, Sym2.eq_iff]
      exact ⟨by rintro ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [hj],
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨v, h2, Or.inl ⟨h1.symm, rfl⟩⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨u, h2, Or.inr ⟨h1.symm, rfl⟩⟩)⟩
  have hinj : Set.InjOn (fun j : Fin N ↦ s((0 : Fin N), j)) ↑(Finset.univ.erase (0 : Fin N)) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at ha hb
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h0b, _⟩; exacts [rfl, absurd h0b.symm hb]
  rw [fermionicEdgeAvg, starGraph_edgeFinset_card, ← himg, Finset.sum_image hinj]
  simpa [fermionicSiteCorr, hnb, starGraph_degree_zero] using optimalityState_star_avg (N := N) hN

end OptimalityWitness

end Papers.arxiv_2410_08322

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Orbits of the hyperoctahedral
   group as Euclidean designs", arXiv:2406.04023, https://arxiv.org/abs/2406.04023. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04023.Defs
public import Papers.arxiv_2406_04023.ExplicitBasesHigh

/-!
# Permutation Invariance, Theorem `\ref{FJ}`, and Vandermonde Identity `\ref{CB}`

Formalizes skew-symmetry cancellation of $f_{6,2}$, $f_{8,3,1}$, and $f_{8,3,2}$ under the
hyperoctahedral group $H$, invariance of weighted sums over $g \in S_{n, j}$, the general
$H$-invariant design characterization (`isEuclideanDesign_iff_of_fullySymmetric`),
**Theorem `\ref{FJ}`** (`theorem_FJ`, `main.tex` lines 273–315) for $t \in \{3, 5, 7, 9\}$,
and Vandermonde's convolution identity (`vandermonde_eq_CB`, `\label{CB}`) from Béla Bajnok,
*Orbits of the hyperoctahedral group as Euclidean designs* (`arXiv:2406.04023v1`).

## Main declarations

* `Papers.«arxiv-2406.04023».canonicalMonoEmb`, `Papers.«arxiv-2406.04023».evalCanonical`,
  `Papers.«arxiv-2406.04023».sum_evalVec_embedMonotone_eq_evalCanonical`
* `Papers.«arxiv-2406.04023».isEuclideanDesign_iff_of_fullySymmetric`,
  `Papers.«arxiv-2406.04023».theorem_FJ`
* `Papers.«arxiv-2406.04023».vandermonde_eq_CB`

## Source correspondence

* `main.tex`:
  * Section 1 & 2 (`\label{FJ}`, `\eqref{DA}`, `\eqref{DB}`, `\eqref{DC}`, lines 273–315,
    595–615): `canonicalMonoEmb`, `evalCanonical`, `sum_evalVec_embedMonotone_eq_evalCanonical`,
    `isEuclideanDesign_iff_of_fullySymmetric`, `theorem_FJ`.
  * Section 2 (`\label{CB}`, line 612): `vandermonde_eq_CB`.

## Formalization notes

None.
-/


@[expose] public section

namespace Papers.arxiv_2406_04023

open MvPolynomial Finset
open scoped BigOperators


/-! ### 4. Permutation Invariance and Theorem FJ -/

/-- Canonical strictly increasing embedding `Fin j → Fin n` (`0 ↦ 0, ..., j - 1 ↦ j - 1`)
for `j ≤ n`. -/
def canonicalMonoEmb (n j : ℕ) (hj : j ≤ n) : StrictMonoEmb n j :=
  ⟨fun a ↦ ⟨a.1, lt_of_lt_of_le a.2 hj⟩, fun _ _ h ↦ h⟩

/-- Canonical evaluation $f(x_1, \dots, x_j)$ on a point $x \in \mathbb{R}^n$ (taking $0$ when
$n < j$, in which case $S_{n, j} = \emptyset$). -/
noncomputable def evalCanonical {n j : ℕ} (f : MvPolynomial (Fin j) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hj : j ≤ n then evalVec (embedMonotone f (canonicalMonoEmb n j hj)) x else 0

/-- Definitional unfolding of `evalCanonical`. -/
theorem evalCanonical_def {n j : ℕ} (f : MvPolynomial (Fin j) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalCanonical f x =
      if hj : j ≤ n then evalVec (embedMonotone f (canonicalMonoEmb n j hj)) x else 0 := rfl

/-- When $j \le n$, `evalCanonical f x` evaluates $f$ along the first $j$ coordinates of $x$. -/
@[simp]
theorem evalCanonical_of_le {n j : ℕ} (hj : j ≤ n) (f : MvPolynomial (Fin j) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalCanonical f x = evalVec (embedMonotone f (canonicalMonoEmb n j hj)) x :=
  dite_eq_left hj

private lemma embedMonotone_eq {n j : ℕ} (f : MvPolynomial (Fin j) ℝ) (g : StrictMonoEmb n j) :
    embedMonotone f g = MvPolynomial.rename g.1 f := rfl

private lemma polyActOrtho_eq {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    polyActOrtho g f = MvPolynomial.linearSubst g.1.transpose f := rfl

private lemma polyCoordTransp_eq {n : ℕ} (i j : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    polyCoordTransp i j f = MvPolynomial.linearSubst (coordTransp i j).1.transpose f := rfl

private lemma permMatrix_mem_hyperoctahedralGroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (⟨σ.permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ σ⟩ :
      Matrix.orthogonalGroup (Fin n) ℝ) ∈ hyperoctahedralGroup n :=
  (mem_hyperoctahedralGroup_iff_isSignedPermMatrix _).mpr ⟨1, σ, by simp⟩

private lemma exists_perm_extending_strictMono {n j : ℕ} (hj : j ≤ n) (g : StrictMonoEmb n j) :
    ∃ σ : Equiv.Perm (Fin n), ∀ a : Fin j, σ ⟨a.1, lt_of_lt_of_le a.2 hj⟩ = g.1 a := by
  classical
  let e : { i : Fin n // i.1 < j } ≃ { y : Fin n // y ∈ Set.range g.1 } :=
    { toFun := fun i ↦ ⟨g.1 ⟨i.1.1, i.2⟩, ⟨⟨i.1.1, i.2⟩, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨(Classical.choose y.2).1, lt_of_lt_of_le (Classical.choose y.2).2 hj⟩,
        (Classical.choose y.2).2⟩
      left_inv := fun i ↦ by
        apply Subtype.ext; apply Fin.ext
        dsimp only
        have hex : g.1 ⟨i.1.1, i.2⟩ ∈ Set.range g.1 := ⟨⟨i.1.1, i.2⟩, rfl⟩
        have hch : Classical.choose hex = ⟨i.1.1, i.2⟩ :=
          g.2.injective (Classical.choose_spec hex)
        exact congrArg Fin.val hch
      right_inv := fun y ↦ by
        apply Subtype.ext
        exact Classical.choose_spec y.2 }
  refine ⟨Equiv.extendSubtype e, fun a ↦ ?_⟩
  have hmem : (⟨a.1, lt_of_lt_of_le a.2 hj⟩ : Fin n).1 < j := a.2
  exact Equiv.extendSubtype_apply_of_mem e (⟨a.1, lt_of_lt_of_le a.2 hj⟩ : Fin n) hmem

/-- For a fully symmetric weighted set $(\mathcal{X}, w)$, the weighted moment of
`embedMonotone f g` agrees with that of `evalCanonical f` for every $g \in S_{n, j}$. -/
theorem sum_evalVec_embedMonotone_eq_evalCanonical {n j : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfs : IsFullySymmetricDesign X w) (s₁ : ℕ) (f : MvPolynomial (Fin j) ℝ)
    (g : StrictMonoEmb n j) :
    ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec (embedMonotone f g) x =
      ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalCanonical f x := by
  have hj : j ≤ n := by
    have hcard := Fintype.card_le_of_injective g.1 g.2.injective
    simpa using hcard
  simp_rw [evalCanonical_def, dite_eq_left hj]
  obtain ⟨σ, hσ⟩ := exists_perm_extending_strictMono hj g
  let σ' : Equiv.Perm (Fin n) := σ.symm
  let gσ : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨σ'.permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ σ'⟩
  have hgσ_mem : gσ ∈ hyperoctahedralGroup n := permMatrix_mem_hyperoctahedralGroup σ'
  have hact : polyActOrtho gσ (embedMonotone f (canonicalMonoEmb n j hj)) =
      embedMonotone f g := by
    rw [polyActOrtho_eq, embedMonotone_eq, embedMonotone_eq]
    have heq : (MvPolynomial.linearSubst gσ.1.transpose).comp
        (MvPolynomial.rename (canonicalMonoEmb n j hj).1) = MvPolynomial.rename g.1 := by
      refine MvPolynomial.algHom_ext fun a ↦ ?_
      simp only [AlgHom.comp_apply, rename_X, MvPolynomial.linearSubst_X]
      change ∑ k : Fin n, C ((σ'.permMatrix ℝ) k ((canonicalMonoEmb n j hj).1 a)) *
        MvPolynomial.X k = MvPolynomial.X (g.1 a)
      simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq]
      have h1 : σ' (g.1 a) = (canonicalMonoEmb n j hj).1 a :=
        σ.symm_apply_eq.mpr (hσ a).symm
      rw [Finset.sum_eq_single (g.1 a)]
      · simp [h1]
      · intro k _ hk
        have hne : σ' k ≠ (canonicalMonoEmb n j hj).1 a := fun heq ↦
          hk (σ'.injective (heq.trans h1.symm))
        simp [hne]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    exact AlgHom.congr_fun heq f
  have hsum := sum_evalVec_polyActOrtho_eq hfs hgσ_mem s₁
    (embedMonotone f (canonicalMonoEmb n j hj))
  rwa [hact] at hsum

private lemma sum_evalVec_embedMonotone_polyF62_eq_zero {n : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfs : IsFullySymmetricDesign X w) (s₁ : ℕ) (g : StrictMonoEmb n 2) :
    ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec (embedMonotone polyF62 g) x = 0 := by
  refine sum_evalVec_eq_zero_of_polyCoordTransp_neg hfs s₁ (i := g.1 0) (j := g.1 1) ?_
  rw [polyCoordTransp_embedMonotone_apply, polyCoordTransp_polyF62, embedMonotone_eq, map_neg]
  rfl

private lemma sum_evalVec_embedMonotone_polyF831_eq_zero {n : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfs : IsFullySymmetricDesign X w) (s₁ : ℕ) (h : StrictMonoEmb n 3) :
    ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec (embedMonotone polyF831 h) x = 0 := by
  refine sum_evalVec_eq_zero_of_polyCoordTransp_neg hfs s₁ (i := h.1 0) (j := h.1 1) ?_
  rw [polyCoordTransp_embedMonotone_apply, polyCoordTransp_polyF831, embedMonotone_eq, map_neg]
  rfl

private lemma sum_evalVec_embedMonotone_polyF832_eq_zero {n : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfs : IsFullySymmetricDesign X w) (s₁ : ℕ) (h : StrictMonoEmb n 3) :
    ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec (embedMonotone polyF832 h) x = 0 := by
  refine sum_evalVec_eq_zero_of_polyCoordTransp_neg hfs s₁ (i := h.1 0) (j := h.1 2) ?_
  rw [polyCoordTransp_embedMonotone_apply, polyCoordTransp_polyF832, embedMonotone_eq, map_neg]
  rfl

private lemma sum_evalVec_mem_FEvenHarm_eq_zero_of_basis {n s : ℕ} {I : Type*} [Finite I]
    (b : Module.Basis I ℝ (FEvenHarm n s)) {X : Finset (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (s₁ : ℕ)
    (hb : ∀ i : I, ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec (b i : MvPolynomial (Fin n) ℝ) x = 0)
    (f : FEvenHarm n s) :
    ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec (f : MvPolynomial (Fin n) ℝ) x = 0 := by
  let _ := Fintype.ofFinite I
  have hrepr := b.sum_repr f
  have hf_eq : (f : MvPolynomial (Fin n) ℝ) =
      ∑ i : I, b.repr f i • (b i : MvPolynomial (Fin n) ℝ) := by
    have h := congrArg (fun u : FEvenHarm n s ↦ (u.1 : MvPolynomial (Fin n) ℝ)) hrepr
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    exact h.symm
  rw [hf_eq]
  have hsum : ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) *
      evalVec (∑ i : I, b.repr f i • (b i : MvPolynomial (Fin n) ℝ)) x =
      ∑ i : I, b.repr f i *
        ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec (b i : MvPolynomial (Fin n) ℝ) x := by
    have heval : ∀ x : EuclideanSpace ℝ (Fin n),
        evalVec (∑ i : I, b.repr f i • (b i : MvPolynomial (Fin n) ℝ)) x =
          ∑ i : I, b.repr f i * evalVec (b i : MvPolynomial (Fin n) ℝ) x := by
      intro x
      rw [evalVec_def, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← evalVec_def, evalVec_smul]
    simp_rw [heval, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [hb i, mul_zero]

private lemma sum_evalVec_mem_FEvenHarm_eq_zero_of_le_one {n m : ℕ} (hn : n ≤ 1)
    {X : Finset (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (s₁ : ℕ) (f : FEvenHarm n (2 * (m + 1))) :
    ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec (f : MvPolynomial (Fin n) ℝ) x = 0 := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hh : (f.1 : MvPolynomial (Fin 0) ℝ).IsHomogeneous (2 * (m + 1)) :=
      (mem_harmonicSubmodule_iff.mp f.1.2).1
    have hval0 : evalVec (f : MvPolynomial (Fin 0) ℝ) x = 0 := by
      have harg : (fun i : Fin 0 ↦ x i) = 0 := Subsingleton.elim _ _
      rw [evalVec_def, harg, MvPolynomial.eval_zero]
      by_contra hne
      have hdeg := hh hne
      simp at hdeg
    rw [hval0, mul_zero]
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hh : (f.1 : MvPolynomial (Fin 1) ℝ).IsHomogeneous (2 * (m + 1)) :=
      (mem_harmonicSubmodule_iff.mp f.1.2).1
    have hlap : laplacian (f.1 : MvPolynomial (Fin 1) ℝ) = 0 :=
      (mem_harmonicSubmodule_iff.mp f.1.2).2
    have h0 : (f.1 : MvPolynomial (Fin 1) ℝ) = 0 := by
      ext d
      change (f.1 : MvPolynomial (Fin 1) ℝ).coeff d = 0
      by_cases hdd : d 0 = 2 * (m + 1)
      · have hlp := congrArg
          (fun p : MvPolynomial (Fin 1) ℝ ↦ p.coeff (Finsupp.single 0 (2 * m))) hlap
        rw [laplacian_apply, Fin.sum_univ_one, coeff_pderiv, coeff_pderiv,
          ← Finsupp.single_add, ← Finsupp.single_add, Finsupp.single_eq_same,
          Finsupp.single_eq_same] at hlp
        change _ = (0 : ℝ) at hlp
        have hsum2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        have hc1 : ((2 * m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        have hc2 : ((2 * m : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        rw [hsum2, mul_eq_zero, mul_eq_zero] at hlp
        have hcoeff0 :
            (f.1 : MvPolynomial (Fin 1) ℝ).coeff (Finsupp.single 0 (2 * (m + 1))) = 0 :=
          (hlp.resolve_right hc2).resolve_right hc1
        have hd_eq : d = Finsupp.single 0 (2 * (m + 1)) :=
          Finsupp.ext fun i ↦ by fin_cases i; simp [hdd]
        rw [hd_eq]
        exact hcoeff0
      · by_contra hne
        have hdeg := hh hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
          Fin.sum_univ_one] at hdeg
        simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
        exact hdd hdeg
    rw [h0]
    simp [evalVec_def]
  · omega

private lemma sum_evalVec_mem_FEvenHarm2_eq_zero {n : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfs : IsFullySymmetricDesign X w) (s₁ : ℕ) (f : FEvenHarm n 2) :
    ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec (f : MvPolynomial (Fin n) ℝ) x = 0 := by
  rcases le_or_gt n 1 with hn1 | hn2
  · exact sum_evalVec_mem_FEvenHarm_eq_zero_of_le_one (m := 0) hn1 s₁ f
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    refine sum_evalVec_mem_FEvenHarm_eq_zero_of_basis (basisFEvenHarm2 k) s₁ (fun i ↦ ?_) f
    have htransp : polyCoordTransp i.castSucc (Fin.last (k + 1))
        ((basisFEvenHarm2 k i : FEvenHarm (k + 2) 2).1 : MvPolynomial (Fin (k + 2)) ℝ) =
        -((basisFEvenHarm2 k i : FEvenHarm (k + 2) 2).1 : MvPolynomial (Fin (k + 2)) ℝ) := by
      rw [coe_basisFEvenHarm2_apply, polyCoordTransp_eq, map_sub, map_pow, map_pow]
      change polyCoordTransp i.castSucc (Fin.last (k + 1)) (MvPolynomial.X i.castSucc) ^ 2 -
        polyCoordTransp i.castSucc (Fin.last (k + 1))
          (MvPolynomial.X (Fin.last (k + 1))) ^ 2 = _
      rw [polyCoordTransp_X, polyCoordTransp_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    exact sum_evalVec_eq_zero_of_polyCoordTransp_neg hfs s₁ htransp

private lemma sum_evalVec_mem_FEvenHarm4_eq_zero {n : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfs : IsFullySymmetricDesign X w) (s₁ : ℕ)
    (h42 : ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalCanonical polyF42 x = 0)
    (f : FEvenHarm n 4) :
    ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec (f : MvPolynomial (Fin n) ℝ) x = 0 := by
  rcases le_or_gt n 1 with hn1 | hn2
  · exact sum_evalVec_mem_FEvenHarm_eq_zero_of_le_one (m := 1) hn1 s₁ f
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    refine sum_evalVec_mem_FEvenHarm_eq_zero_of_basis (basisFEvenHarm4 k) s₁ (fun g ↦ ?_) f
    simp_rw [coe_basisFEvenHarm4_apply]
    rw [sum_evalVec_embedMonotone_eq_evalCanonical hfs s₁ polyF42 g, h42]

private lemma sum_evalVec_mem_FEvenHarm6_eq_zero {n : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfs : IsFullySymmetricDesign X w) (s₁ : ℕ)
    (h63 : ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalCanonical polyF63 x = 0)
    (f : FEvenHarm n 6) :
    ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec (f : MvPolynomial (Fin n) ℝ) x = 0 := by
  rcases le_or_gt n 1 with hn1 | hn2
  · exact sum_evalVec_mem_FEvenHarm_eq_zero_of_le_one (m := 2) hn1 s₁ f
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    refine sum_evalVec_mem_FEvenHarm_eq_zero_of_basis (basisFEvenHarm6 k) s₁ (fun idx ↦ ?_) f
    rcases idx with g | h
    · simp_rw [coe_basisFEvenHarm6_inl_apply]
      exact sum_evalVec_embedMonotone_polyF62_eq_zero hfs s₁ g
    · simp_rw [coe_basisFEvenHarm6_inr_apply]
      rw [sum_evalVec_embedMonotone_eq_evalCanonical hfs s₁ polyF63 h, h63]

private lemma sum_evalVec_mem_FEvenHarm8_eq_zero {n : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfs : IsFullySymmetricDesign X w) (s₁ : ℕ)
    (h82 : ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalCanonical polyF82 x = 0)
    (h84 : ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalCanonical polyF84 x = 0)
    (f : FEvenHarm n 8) :
    ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec (f : MvPolynomial (Fin n) ℝ) x = 0 := by
  rcases le_or_gt n 1 with hn1 | hn2
  · exact sum_evalVec_mem_FEvenHarm_eq_zero_of_le_one (m := 3) hn1 s₁ f
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    refine sum_evalVec_mem_FEvenHarm_eq_zero_of_basis (basisFEvenHarm8 k) s₁ (fun idx ↦ ?_) f
    rcases idx with (g | h₁) | (h₂ | q)
    · simp_rw [coe_basisFEvenHarm8_inl_inl_apply]
      rw [sum_evalVec_embedMonotone_eq_evalCanonical hfs s₁ polyF82 g, h82]
    · simp_rw [coe_basisFEvenHarm8_inl_inr_apply]
      exact sum_evalVec_embedMonotone_polyF831_eq_zero hfs s₁ h₁
    · simp_rw [coe_basisFEvenHarm8_inr_inl_apply]
      exact sum_evalVec_embedMonotone_polyF832_eq_zero hfs s₁ h₂
    · simp_rw [coe_basisFEvenHarm8_inr_inr_apply]
      rw [sum_evalVec_embedMonotone_eq_evalCanonical hfs s₁ polyF84 q, h84]

/-- General $H$-invariant weight characterization of Euclidean $3$-, $5$-, $7$-, and $9$-designs
for a fully symmetric weighted set $(\mathcal{X}, w)$ in $\mathbb{R}^n$ ($n \ge 1$). -/
theorem isEuclideanDesign_iff_of_fullySymmetric {n : ℕ} (hn : 1 ≤ n)
    {X : Finset (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfs : IsFullySymmetricDesign X w) :
    (IsEuclideanDesign X w 3 ↔ (∀ x ∈ X, x ≠ 0) ∧ (∀ x ∈ X, 0 < w x)) ∧
    (IsEuclideanDesign X w 5 ↔
      (∀ x ∈ X, x ≠ 0) ∧ (∀ x ∈ X, 0 < w x) ∧
      ∑ x ∈ X, w x * evalCanonical polyF42 x = 0) ∧
    (IsEuclideanDesign X w 7 ↔
      (∀ x ∈ X, x ≠ 0) ∧ (∀ x ∈ X, 0 < w x) ∧
      (∀ s₁ ∈ ({0, 1} : Finset ℕ),
        ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalCanonical polyF42 x = 0) ∧
      ∑ x ∈ X, w x * evalCanonical polyF63 x = 0) ∧
    (IsEuclideanDesign X w 9 ↔
      (∀ x ∈ X, x ≠ 0) ∧ (∀ x ∈ X, 0 < w x) ∧
      (∀ s₁ ∈ ({0, 1, 2} : Finset ℕ),
        ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalCanonical polyF42 x = 0) ∧
      (∀ s₂ ∈ ({0, 1} : Finset ℕ),
        ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₂) * evalCanonical polyF63 x = 0) ∧
      ∑ x ∈ X, w x * evalCanonical polyF82 x = 0 ∧
      ∑ x ∈ X, w x * evalCanonical polyF84 x = 0) := by
  have heval_canon : ∀ {j s : ℕ} (p : MvPolynomial (Fin j) ℝ)
      (hp_harm : p ∈ harmonicSubmodule (Fin j) ℝ s) (hp_fev : IsFullyEvenPoly p)
      (s₁ : ℕ),
      (∀ f ∈ FEvenHarm n s, ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) *
        evalVec (f : MvPolynomial (Fin n) ℝ) x = 0) →
      ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalCanonical p x = 0 := by
    intro j s p hp_harm hp_fev s₁ hall
    simp_rw [evalCanonical_def]
    split_ifs with hj
    · let f : FEvenHarm n s :=
        ⟨⟨embedMonotone p (canonicalMonoEmb n j hj),
            embedMonotone_mem_harmonicSubmodule hp_harm _⟩,
          embedMonotone_isFullyEvenPoly hp_fev _⟩
      exact hall f f.2
    · simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [prop_ABBB hn hfs 3]
    refine ⟨fun ⟨hx0, hw, _⟩ ↦ ⟨hx0, hw⟩,
      fun ⟨hx0, hw⟩ ↦ ⟨hx0, hw, fun s₁ s hs₁ hs_even hs2 hst f hf ↦ ?_⟩⟩
    obtain rfl : s = 2 := by
      rcases hs_even with ⟨r, hr⟩
      omega
    exact sum_evalVec_mem_FEvenHarm2_eq_zero hfs s₁ ⟨f, hf⟩
  · rw [prop_ABBB hn hfs 5]
    refine ⟨fun ⟨hx0, hw, hall⟩ ↦ ⟨hx0, hw, ?_⟩,
      fun ⟨hx0, hw, h42⟩ ↦ ⟨hx0, hw, fun s₁ s hs₁ hs_even hs2 hst f hf ↦ ?_⟩⟩
    · have h0 := heval_canon polyF42 polyF42_mem_harmonicSubmodule polyF42_isFullyEvenPoly 0
        (hall 0 4 (by omega) (by decide) (by omega) (by omega))
      simpa using h0
    · have hs_cases : s = 2 ∨ s = 4 := by
        rcases hs_even with ⟨r, hr⟩
        omega
      rcases hs_cases with rfl | rfl
      · exact sum_evalVec_mem_FEvenHarm2_eq_zero hfs s₁ ⟨f, hf⟩
      · obtain rfl : s₁ = 0 := by omega
        have h42' : ∑ x ∈ X, w x * ‖x‖ ^ (2 * 0) * evalCanonical polyF42 x = 0 := by
          simpa using h42
        exact sum_evalVec_mem_FEvenHarm4_eq_zero hfs 0 h42' ⟨f, hf⟩
  · rw [prop_ABBB hn hfs 7]
    refine ⟨fun ⟨hx0, hw, hall⟩ ↦ ⟨hx0, hw, fun s₁ hs₁ ↦ ?_, ?_⟩,
      fun ⟨hx0, hw, h42, h63⟩ ↦ ⟨hx0, hw, fun s₁ s hs₁ hs_even hs2 hst f hf ↦ ?_⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁
      rcases hs₁ with rfl | rfl
      · exact heval_canon polyF42 polyF42_mem_harmonicSubmodule polyF42_isFullyEvenPoly 0
          (hall 0 4 (by omega) (by decide) (by omega) (by omega))
      · exact heval_canon polyF42 polyF42_mem_harmonicSubmodule polyF42_isFullyEvenPoly 1
          (hall 1 4 (by omega) (by decide) (by omega) (by omega))
    · have h0 := heval_canon polyF63 polyF63_mem_harmonicSubmodule polyF63_isFullyEvenPoly 0
        (hall 0 6 (by omega) (by decide) (by omega) (by omega))
      simpa using h0
    · have hs_cases : s = 2 ∨ s = 4 ∨ s = 6 := by
        rcases hs_even with ⟨r, hr⟩
        omega
      rcases hs_cases with rfl | rfl | rfl
      · exact sum_evalVec_mem_FEvenHarm2_eq_zero hfs s₁ ⟨f, hf⟩
      · have hs₁_cases : s₁ = 0 ∨ s₁ = 1 := by omega
        rcases hs₁_cases with rfl | rfl
        · exact sum_evalVec_mem_FEvenHarm4_eq_zero hfs 0 (h42 0 (by simp)) ⟨f, hf⟩
        · exact sum_evalVec_mem_FEvenHarm4_eq_zero hfs 1 (h42 1 (by simp)) ⟨f, hf⟩
      · obtain rfl : s₁ = 0 := by omega
        have h63' : ∑ x ∈ X, w x * ‖x‖ ^ (2 * 0) * evalCanonical polyF63 x = 0 := by
          simpa using h63
        exact sum_evalVec_mem_FEvenHarm6_eq_zero hfs 0 h63' ⟨f, hf⟩
  · rw [prop_ABBB hn hfs 9]
    refine ⟨fun ⟨hx0, hw, hall⟩ ↦ ⟨hx0, hw, fun s₁ hs₁ ↦ ?_, fun s₂ hs₂ ↦ ?_, ?_, ?_⟩,
      fun ⟨hx0, hw, h42, h63, h82, h84⟩ ↦ ⟨hx0, hw, fun s₁ s hs₁ hs_even hs2 hst f hf ↦ ?_⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁
      rcases hs₁ with rfl | rfl | rfl
      · exact heval_canon polyF42 polyF42_mem_harmonicSubmodule polyF42_isFullyEvenPoly 0
          (hall 0 4 (by omega) (by decide) (by omega) (by omega))
      · exact heval_canon polyF42 polyF42_mem_harmonicSubmodule polyF42_isFullyEvenPoly 1
          (hall 1 4 (by omega) (by decide) (by omega) (by omega))
      · exact heval_canon polyF42 polyF42_mem_harmonicSubmodule polyF42_isFullyEvenPoly 2
          (hall 2 4 (by omega) (by decide) (by omega) (by omega))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs₂
      rcases hs₂ with rfl | rfl
      · exact heval_canon polyF63 polyF63_mem_harmonicSubmodule polyF63_isFullyEvenPoly 0
          (hall 0 6 (by omega) (by decide) (by omega) (by omega))
      · exact heval_canon polyF63 polyF63_mem_harmonicSubmodule polyF63_isFullyEvenPoly 1
          (hall 1 6 (by omega) (by decide) (by omega) (by omega))
    · have h0 := heval_canon polyF82 polyF82_mem_harmonicSubmodule polyF82_isFullyEvenPoly 0
        (hall 0 8 (by omega) (by decide) (by omega) (by omega))
      simpa using h0
    · have h0 := heval_canon polyF84 polyF84_mem_harmonicSubmodule polyF84_isFullyEvenPoly 0
        (hall 0 8 (by omega) (by decide) (by omega) (by omega))
      simpa using h0
    · have hs_cases : s = 2 ∨ s = 4 ∨ s = 6 ∨ s = 8 := by
        rcases hs_even with ⟨r, hr⟩
        omega
      rcases hs_cases with rfl | rfl | rfl | rfl
      · exact sum_evalVec_mem_FEvenHarm2_eq_zero hfs s₁ ⟨f, hf⟩
      · have hs₁_cases : s₁ = 0 ∨ s₁ = 1 ∨ s₁ = 2 := by omega
        rcases hs₁_cases with rfl | rfl | rfl
        · exact sum_evalVec_mem_FEvenHarm4_eq_zero hfs 0 (h42 0 (by simp)) ⟨f, hf⟩
        · exact sum_evalVec_mem_FEvenHarm4_eq_zero hfs 1 (h42 1 (by simp)) ⟨f, hf⟩
        · exact sum_evalVec_mem_FEvenHarm4_eq_zero hfs 2 (h42 2 (by simp)) ⟨f, hf⟩
      · have hs₁_cases : s₁ = 0 ∨ s₁ = 1 := by omega
        rcases hs₁_cases with rfl | rfl
        · exact sum_evalVec_mem_FEvenHarm6_eq_zero hfs 0 (h63 0 (by simp)) ⟨f, hf⟩
        · exact sum_evalVec_mem_FEvenHarm6_eq_zero hfs 1 (h63 1 (by simp)) ⟨f, hf⟩
      · obtain rfl : s₁ = 0 := by omega
        have h82' : ∑ x ∈ X, w x * ‖x‖ ^ (2 * 0) * evalCanonical polyF82 x = 0 := by
          simpa using h82
        have h84' : ∑ x ∈ X, w x * ‖x‖ ^ (2 * 0) * evalCanonical polyF84 x = 0 := by
          simpa using h84
        exact sum_evalVec_mem_FEvenHarm8_eq_zero hfs 0 h82' h84' ⟨f, hf⟩

private lemma sum_layer_eq_sum_X_of_layer_const {n : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_r : ℝ → ℝ} (hw_layer : ∀ r ∈ normSpectrum X, ∀ x ∈ layer X r, w x = w_r r)
    (s₁ : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∑ r ∈ normSpectrum X, ∑ x ∈ layer X r, w_r r * r ^ (2 * s₁) * g x =
      ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * g x := by
  rw [sum_eq_sum_normSpectrum_layer X (fun x ↦ w x * ‖x‖ ^ (2 * s₁) * g x)]
  refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun x hx ↦ ?_
  have hxr : ‖x‖ = r := (Finset.mem_filter.mp hx).2
  rw [hw_layer r hr x hx, hxr]

/-- **Theorem FJ**: suppose $(\mathcal{X}, w)$ is fully symmetric in $\mathbb{R}^n$
($n \ge 1$, $\mathcal{X} \subset \mathbb{R}^n \setminus \{0\}$, $w > 0$) with norm spectrum $R$
and layer-constant weights $w(x) = w_r$ on each layer $\mathcal{X}_r$. Then:
1. $(\mathcal{X}, w)$ is at least a Euclidean $3$-design;
2. $(\mathcal{X}, w)$ is a Euclidean $5$-design iff the degree-$4$ canonical moment
   $\sum_{r \in R} \sum_{x \in \mathcal{X}_r} w_r f_{4,2}(x) = 0$ holds;
3. $(\mathcal{X}, w)$ is a Euclidean $7$-design iff the degree-$4$ canonical moments with radial
   factors $r^{2s_1}$ vanish for $s_1 = 0, 1$ and the degree-$6$ canonical moment of $f_{6,3}$
   vanishes;
4. $(\mathcal{X}, w)$ is a Euclidean $9$-design iff the degree-$4$ canonical moments with radial
   factors $r^{2s_1}$ vanish for $s_1 = 0, 1, 2$, the degree-$6$ canonical moments of $f_{6,3}$
   with radial factors $r^{2s_2}$ vanish for $s_2 = 0, 1$, and the degree-$8$ canonical moments
   of $f_{8,2}$ and $f_{8,4}$ vanish. -/
theorem theorem_FJ {n : ℕ} (hn : 1 ≤ n) {X : Finset (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hfs : IsFullySymmetricDesign X w)
    (hx0 : ∀ x ∈ X, x ≠ 0) (hw : ∀ x ∈ X, 0 < w x)
    {w_r : ℝ → ℝ} (hw_layer : ∀ r ∈ normSpectrum X, ∀ x ∈ layer X r, w x = w_r r) :
    IsEuclideanDesign X w 3 ∧
    (IsEuclideanDesign X w 5 ↔
      ∑ r ∈ normSpectrum X, ∑ x ∈ layer X r, w_r r * evalCanonical polyF42 x = 0) ∧
    (IsEuclideanDesign X w 7 ↔
      (∀ s₁ ∈ ({0, 1} : Finset ℕ),
        ∑ r ∈ normSpectrum X, ∑ x ∈ layer X r,
          w_r r * r ^ (2 * s₁) * evalCanonical polyF42 x = 0) ∧
      ∑ r ∈ normSpectrum X, ∑ x ∈ layer X r, w_r r * evalCanonical polyF63 x = 0) ∧
    (IsEuclideanDesign X w 9 ↔
      (∀ s₁ ∈ ({0, 1, 2} : Finset ℕ),
        ∑ r ∈ normSpectrum X, ∑ x ∈ layer X r, w_r r * r ^ (2 * s₁) * evalCanonical polyF42 x = 0) ∧
      (∀ s₂ ∈ ({0, 1} : Finset ℕ),
        ∑ r ∈ normSpectrum X, ∑ x ∈ layer X r, w_r r * r ^ (2 * s₂) * evalCanonical polyF63 x = 0) ∧
      ∑ r ∈ normSpectrum X, ∑ x ∈ layer X r, w_r r * evalCanonical polyF82 x = 0 ∧
      ∑ r ∈ normSpectrum X, ∑ x ∈ layer X r, w_r r * evalCanonical polyF84 x = 0) := by
  obtain ⟨h3, h5, h7, h9⟩ := isEuclideanDesign_iff_of_fullySymmetric hn hfs
  have hlayer0 : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ∑ r ∈ normSpectrum X, ∑ x ∈ layer X r, w_r r * g x = ∑ x ∈ X, w x * g x := by
    intro g
    simpa using sum_layer_eq_sum_X_of_layer_const hw_layer 0 g
  refine ⟨h3.mpr ⟨hx0, hw⟩, ?_, ?_, ?_⟩
  · rw [h5, hlayer0]
    exact ⟨fun ⟨_, _, h42⟩ ↦ h42, fun h42 ↦ ⟨hx0, hw, h42⟩⟩
  · rw [h7]
    simp_rw [sum_layer_eq_sum_X_of_layer_const hw_layer, hlayer0]
    exact ⟨fun ⟨_, _, h42, h63⟩ ↦ ⟨h42, h63⟩, fun ⟨h42, h63⟩ ↦ ⟨hx0, hw, h42, h63⟩⟩
  · rw [h9]
    simp_rw [sum_layer_eq_sum_X_of_layer_const hw_layer, hlayer0]
    refine ⟨fun ⟨_, _, h42, h63, h82, h84⟩ ↦ ⟨h42, h63, h82, h84⟩,
      fun ⟨h42, h63, h82, h84⟩ ↦ ⟨hx0, hw, h42, h63, h82, h84⟩⟩

/-! ### 5. Vandermonde's Convolution Identity -/

private lemma vandermonde_choose_add_two (m n : ℕ) :
    Nat.choose (m + n) (m + 2) =
      ∑ i ∈ Finset.range (m + 1), Nat.choose m i * Nat.choose n (i + 2) := by
  have hpoly : ((1 + Polynomial.X : Polynomial ℕ) ^ m * (1 + Polynomial.X) ^ n).coeff (m + 2) =
      ((1 + Polynomial.X : Polynomial ℕ) ^ (m + n)).coeff (m + 2) := by
    rw [← pow_add]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun p q ↦ ((1 + Polynomial.X : Polynomial ℕ) ^ m).coeff p *
      ((1 + Polynomial.X : Polynomial ℕ) ^ n).coeff q)] at hpoly
  have h1X : ∀ (r k : ℕ), ((1 + Polynomial.X : Polynomial ℕ) ^ r).coeff k = Nat.choose r k := by
    intro r k
    rw [add_comm, Polynomial.coeff_X_add_one_pow, Nat.cast_id]
  simp_rw [h1X] at hpoly
  rw [← hpoly, Finset.sum_range_succ, Finset.sum_range_succ,
    Nat.choose_eq_zero_of_lt (by omega : m < m + 2),
    Nat.choose_eq_zero_of_lt (by omega : m < m + 1), zero_mul, zero_mul, add_zero, add_zero]
  refine Finset.sum_bij (fun i _ ↦ m - i)
    (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun a ha b hb h ↦ by
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      omega)
    (fun p hp ↦ ⟨m - p, Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega),
      by have := Finset.mem_range.mp hp; omega⟩)
    (fun i hi ↦ ?_)
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : m + 2 - i = m - i + 2 := by omega
  rw [Nat.choose_symm him, hsub]

/-- **Vandermonde's convolution identity**: for $n \ge 2$ and every even $s \ge 4$,
$$\binom{n + s/2 - 2}{n - 2} = \sum_{j = 2}^{s/2} \binom{s/2 - 2}{j - 2} \binom{n}{j}.$$ -/
theorem vandermonde_eq_CB {n s : ℕ} (hn : 2 ≤ n) (hs : Even s) (hs4 : 4 ≤ s) :
    Nat.choose (n + s / 2 - 2) (n - 2) =
      ∑ j ∈ Finset.Icc 2 (s / 2), Nat.choose (s / 2 - 2) (j - 2) * Nat.choose n j := by
  obtain ⟨m, rfl⟩ : ∃ m, s = 2 * (m + 2) := ⟨s / 2 - 2, by rcases hs with ⟨r, hr⟩; omega⟩
  have hdiv : 2 * (m + 2) / 2 = m + 2 := by omega
  rw [hdiv]
  have hlhs : Nat.choose (n + (m + 2) - 2) (n - 2) = Nat.choose (m + n) (m + 2) := by
    have h1 : n + (m + 2) - 2 = m + n := by omega
    have h2 : n - 2 = (m + n) - (m + 2) := by omega
    rw [h1, h2, ← Nat.choose_symm (by omega : m + 2 ≤ m + n)]
  rw [hlhs, vandermonde_choose_add_two m n]
  refine Finset.sum_bij (fun i _ ↦ i + 2)
    (fun i hi ↦ by
      have hlt := Finset.mem_range.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ by
      rcases Finset.mem_Icc.mp hj with ⟨hj2, hjm⟩
      exact ⟨j - 2, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun i _ ↦ by simp)

end Papers.arxiv_2406_04023

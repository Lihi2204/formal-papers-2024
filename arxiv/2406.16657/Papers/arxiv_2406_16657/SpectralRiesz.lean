module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Ruben Weinmann, "The Coherent State
   Transform and an Application to the Hyperbolic Laplacian", arXiv:2406.16657 (v2),
   https://arxiv.org/abs/2406.16657v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.OverfillingFamily
public import TauCeti.Analysis.PDE.Spectrum.Sequence

/-!
# Spectral Riesz Means, Domain Monotonicity, and Berezin Trace Bounds for Dirichlet Operators

Spectral-variational Riesz-mean framework for divergence-form elliptic operators `-div (a ∇u)` with
homogeneous Dirichlet boundary conditions on nonempty bounded open sets `Ω ⊆ ℝⁿ⁺¹` for Timon
Ruben Weinmann, *The Coherent State Transform and an Application to the Hyperbolic Laplacian*
(`arXiv:2406.16657v2`), verified under standard Lean axioms:

- `rieszSum`: first-order Riesz mean `∑' k, max (λ - κₖ) 0` (`main.tex:96, 102, 215, 314`) and
  its basic properties;
- `DirichletEigenData`: bundled Dirichlet spectral resolution `(eₖ, κₖ, uₖ)` on `Ω`, constructed
  for uniformly elliptic bounded symmetric matrix fields (`exists_dirichletEigenData`) and the
  Dirichlet Laplacian (`exists_dirichletEigenData_laplacian`), backing eigenfunction/eigenvalue
  expansions in Section 2.4 (`main.tex:214, 242–243`), Section 3.2 (`main.tex:313`), and
  Section 3.3 (`main.tex:448, 455–457`);
- Courant–Fischer min-max bounds (`DirichletEigenData.kappa_le_of_finrank_eq_succ`,
  `DirichletEigenData.energyFormH1_le_kappa_of_mem_span`), uniqueness of the spectrum
  (`rieszSum_eq_of_dirichletEigenData`), and domain monotonicity (`rieszSum_mono_domain`), used
  in Section 2.4 (`Proposition 2.9`, `main.tex:218–219`) and Section 3.2 (`Theorem 3.2`,
  `main.tex:330`);
- Complexified eigenbasis `DirichletEigenData.basisℂ`, finite-rank trace-class spectral multiplier
  `spectralRieszOp`, Berezin trace identity (`rieszSum_eq_integral_of_isOverfilling`, applying
  Section 2.1 `Theorem 2.2` `\label{trace}` at `main.tex:130–133` as in `main.tex:218–223,
  330–331`), and the energy-space Parseval plus discrete Jensen lower bound
  (`le_tsum_riesz_inner_sq_of_mem_w1p0`, backing `main.tex:224–225, 331`).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_16657

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

/-! ### Riesz sums of spectral sequences -/

section RieszSum

/-- The first-order Riesz mean `∑' k, max (lam - kappa k) 0` of `kappa : ℕ → ℝ` at `lam : ℝ`. -/
def rieszSum (kappa : ℕ → ℝ) (lam : ℝ) : ℝ := ∑' k : ℕ, max (lam - kappa k) 0

/-- Definitional unfolding of `rieszSum`. -/
theorem rieszSum_def (kappa : ℕ → ℝ) (lam : ℝ) :
    rieszSum kappa lam = ∑' k : ℕ, max (lam - kappa k) 0 := by rfl

/-- Every Riesz sum is nonnegative. -/
theorem rieszSum_nonneg (kappa : ℕ → ℝ) (lam : ℝ) : 0 ≤ rieszSum kappa lam :=
  tsum_nonneg fun _ ↦ le_max_right _ _

/-- If `kappa k → ∞` as `k → ∞`, then `{k : ℕ | kappa k < lam}` is finite. -/
theorem finite_setOf_lt_of_tendsto {kappa : ℕ → ℝ} (ht : Tendsto kappa atTop atTop) (lam : ℝ) :
    {k : ℕ | kappa k < lam}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_ge_atTop lam)
  refine (Set.finite_lt_nat N).subset fun k hk ↦ ?_
  by_contra hle; exact (not_le_of_gt hk) (hN k (Nat.not_lt.1 hle))

/-- If `kappa k → ∞`, the Riesz summand `k ↦ max (lam - kappa k) 0` is summable. -/
theorem summable_max_sub_zero_of_tendsto {kappa : ℕ → ℝ}
    (ht : Tendsto kappa atTop atTop) (lam : ℝ) : Summable fun k : ℕ ↦ max (lam - kappa k) 0 := by
  classical
  refine summable_of_ne_finset_zero
    (s := (finite_setOf_lt_of_tendsto ht lam).toFinset) fun k hk ↦ ?_
  rw [Finite.mem_toFinset, mem_ofPred_eq, not_lt] at hk; exact max_eq_right (sub_nonpos.2 hk)

/-- If `s : Finset ℕ` captures `{k | kappa k < lam}`, `rieszSum kappa lam` equals
`∑ k ∈ s, (lam - kappa k)`. -/
theorem rieszSum_eq_sum_finset {kappa : ℕ → ℝ} {lam : ℝ} {s : Finset ℕ}
    (hs : ∀ k : ℕ, k ∈ s ↔ kappa k < lam) : rieszSum kappa lam = ∑ k ∈ s, (lam - kappa k) := by
  rw [rieszSum_def, tsum_eq_sum (s := s)]
  · exact Finset.sum_congr rfl fun k hk ↦ max_eq_left (sub_nonneg.2 ((hs k).1 hk).le)
  · intro k hk; exact max_eq_right (sub_nonpos.2 (not_lt.1 fun hlt ↦ hk ((hs k).2 hlt)))

/-- Finite-sum evaluation of `rieszSum` when `kappa k → ∞`. -/
theorem rieszSum_eq_sum_finset_of_tendsto {kappa : ℕ → ℝ}
    (ht : Tendsto kappa atTop atTop) (lam : ℝ) :
    rieszSum kappa lam = ∑ k ∈ (finite_setOf_lt_of_tendsto ht lam).toFinset, (lam - kappa k) :=
  rieszSum_eq_sum_finset fun _ ↦ Finite.mem_toFinset _

/-- `rieszSum kappa lam` is monotone nondecreasing in `lam` when `kappa k → ∞`. -/
theorem rieszSum_mono_lam {kappa : ℕ → ℝ} (ht : Tendsto kappa atTop atTop)
    {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) : rieszSum kappa lam₁ ≤ rieszSum kappa lam₂ :=
  (summable_max_sub_zero_of_tendsto ht lam₁).tsum_le_tsum
    (fun _ ↦ max_le_max_right 0 (sub_le_sub_right hlam _))
    (summable_max_sub_zero_of_tendsto ht lam₂)

/-- `rieszSum kappa lam` is antitone in `kappa`. -/
theorem rieszSum_anti_kappa {kappa₁ kappa₂ : ℕ → ℝ} (ht₁ : Tendsto kappa₁ atTop atTop)
    (hkappa : ∀ k : ℕ, kappa₁ k ≤ kappa₂ k) (lam : ℝ) :
    rieszSum kappa₂ lam ≤ rieszSum kappa₁ lam :=
  (summable_max_sub_zero_of_tendsto (tendsto_atTop_mono hkappa ht₁) lam).tsum_le_tsum
    (fun k ↦ max_le_max_right 0 (sub_le_sub_left (hkappa k) _))
    (summable_max_sub_zero_of_tendsto ht₁ lam)

/-- If `kappa` is monotone and `lam ≤ kappa 0`, then `rieszSum kappa lam = 0`. -/
theorem rieszSum_eq_zero_of_le {kappa : ℕ → ℝ} {lam : ℝ}
    (hlam : lam ≤ kappa 0) (hmono : Monotone kappa) : rieszSum kappa lam = 0 := by
  have hzero : (fun k : ℕ ↦ max (lam - kappa k) 0) = fun _ ↦ 0 :=
    funext fun k ↦ max_eq_right (sub_nonpos.2 (hlam.trans (hmono (Nat.zero_le k))))
  rw [rieszSum_def, hzero, tsum_zero]

end RieszSum

/-! ### Dirichlet spectral enumeration (`DirichletEigenData`) -/

section EigenData

/-- Bundled Dirichlet spectral data `(basis, kappa, u)` for `-div (a ∇u)` on `Ω ⊆ ℝⁿ⁺¹`. -/
structure DirichletEigenData {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) where
  /-- Orthonormal Hilbert basis of `L²(Ω)` consisting of Dirichlet eigenfunctions. -/
  basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
  /-- Nondecreasing divergent enumeration of Dirichlet eigenvalues with multiplicity. -/
  kappa : ℕ → ℝ
  /-- Weak eigenfunctions in `W^{1,2}_0(Ω)` lifting `basis`. -/
  u : ℕ → TauCeti.W1p0 volume Ω 2
  /-- Positivity of the principal Dirichlet eigenvalue. -/
  kappa_zero_pos : 0 < kappa 0
  /-- Nondecreasing ordering of eigenvalues. -/
  kappa_mono : Monotone kappa
  /-- Divergence of eigenvalues to `+∞`. -/
  kappa_tendsto : Tendsto kappa atTop atTop
  /-- Compatibility of `u k` with `basis k` in `L²(Ω)`. -/
  value_u : ∀ k : ℕ, TauCeti.W1p.value (u k : TauCeti.W1p volume Ω 2) = basis k
  /-- Weak Dirichlet eigenvalue identity `a(uₖ, v) = κₖ ⟪eₖ, v⟫_{L²(Ω)}`. -/
  weak_eig : ∀ (k : ℕ) (v : TauCeti.W1p0 volume Ω 2),
    TauCeti.PDE.energyFormH1 a 0 0 (u k : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) =
      kappa k * ⟪basis k, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ
  /-- Exhaustion of the Dirichlet spectrum by `kappa`. -/
  eig_iff : ∀ kappa' : ℝ,
    TauCeti.PDE.IsDirichletEigenvalue volume Ω a 0 0 kappa' ↔ ∃ k : ℕ, kappa k = kappa'

namespace DirichletEigenData

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- Every eigenvalue `d.kappa k` is strictly positive. -/
theorem kappa_pos (d : DirichletEigenData Ω a) (k : ℕ) : 0 < d.kappa k :=
  d.kappa_zero_pos.trans_le (d.kappa_mono (Nat.zero_le k))

/-- Diagonal energy `a(uₖ, uₖ) = κₖ`. -/
theorem energyFormH1_u_u (d : DirichletEigenData Ω a) (k : ℕ) :
    TauCeti.PDE.energyFormH1 a 0 0 (d.u k : TauCeti.W1p volume Ω 2)
      (d.u k : TauCeti.W1p volume Ω 2) = d.kappa k := by
  rw [d.weak_eig k (d.u k), d.value_u k, real_inner_self_eq_norm_sq,
    d.basis.orthonormal.1 k, one_pow, mul_one]

/-- Off-diagonal energy orthogonality `a(uⱼ, uₖ) = 0` for `j ≠ k`. -/
theorem energyFormH1_u_ne (d : DirichletEigenData Ω a) {j k : ℕ} (hjk : j ≠ k) :
    TauCeti.PDE.energyFormH1 a 0 0 (d.u j : TauCeti.W1p volume Ω 2)
      (d.u k : TauCeti.W1p volume Ω 2) = 0 := by
  rw [d.weak_eig j (d.u k), d.value_u k, d.basis.orthonormal.2 hjk, mul_zero]

/-- Linear independence of `d.u` in `W^{1,2}_0(Ω)`. -/
theorem u_linearIndependent (d : DirichletEigenData Ω a) : LinearIndependent ℝ d.u := by
  refine LinearIndependent.of_comp TauCeti.W1p0.valueL.toLinearMap ?_
  have hcomp : (TauCeti.W1p0.valueL.toLinearMap ∘ d.u) = d.basis :=
    funext fun k ↦ by simp [TauCeti.W1p0.valueL_apply, d.value_u k]
  rw [hcomp]; exact d.basis.orthonormal.linearIndependent

end DirichletEigenData

/-- Existence of `DirichletEigenData` on any nonempty bounded open `Ω ⊆ ℝⁿ⁺¹` for any measurable,
almost-everywhere symmetric, uniformly elliptic matrix field `a`. -/
theorem exists_dirichletEigenData {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hellip : TauCeti.PDE.UniformlyEllipticOn
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ha_meas : AEStronglyMeasurable a (volume.restrict Ω))
    (ha_symm : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), (a x).IsSymm) :
    Nonempty (DirichletEigenData Ω a) := by
  have hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ω) :=
    TauCeti.PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0)
      hellip.upper_nonneg ha_meas aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _x hx eta xi ↦ hellip.upper_bound hx eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  obtain ⟨R, hball⟩ := hOmega_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
  have hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 hcoeff) :=
    hellip.isCoercive_energyFormH1L0_of_subset_ball ha_meas aestronglyMeasurable_const
      aestronglyMeasurable_const (beta := 0) (fun _ _ ↦ by simp)
      (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hball (by simp [hellip.pos]) hcoeff
  have hsymm : ∀ u v : TauCeti.W1p0 volume Ω 2,
      TauCeti.PDE.energyFormH1 a 0 0 (u : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) =
      TauCeti.PDE.energyFormH1 a 0 0 (v : TauCeti.W1p volume Ω 2) (u : TauCeti.W1p volume Ω 2) :=
    fun u v ↦ TauCeti.PDE.energyFormH1_comm_of_isSymm_ae ha_symm u v
  obtain ⟨basis, kappa, u, hmono, htendsto, hkappa0, hval, hweak, heig, _⟩ :=
    TauCeti.PDE.exists_hilbertBasis_nat_isDirichletEigenvalue_monotone
      hcoeff hcoercive hOmega_bdd hsymm hOmega_ne
  refine ⟨{
    basis := basis, kappa := kappa, u := u
    kappa_zero_pos := hkappa0 ▸
      TauCeti.PDE.firstDirichletEigenvalue_pos hcoeff hcoercive hOmega_bdd hsymm hOmega_ne
    kappa_mono := hmono, kappa_tendsto := htendsto, value_u := hval
    weak_eig := fun k v ↦ by have hw := hweak k v; rwa [hval k] at hw
    eig_iff := heig
  }⟩

/-- Existence of `DirichletEigenData` for the Dirichlet Laplacian `-Δ` (`a = fun _ ↦ 1`). -/
theorem exists_dirichletEigenData_laplacian {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty) :
    Nonempty (DirichletEigenData Ω (fun _ ↦ 1)) :=
  exists_dirichletEigenData hOmega_bdd hOmega_ne (TauCeti.PDE.uniformlyEllipticOn_const_one_one _)
    aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ ↦ Matrix.isSymm_one)

end EigenData

/-! ### Courant–Fischer min-max characterization and domain monotonicity -/

section CourantFischer

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- If `a` is positive semidefinite a.e. on `Ω`, `energyFormH1 a 0 0` is nonnegative on
`W^{1,2}_0(Ω)`. -/
theorem energyFormH1_self_nonneg_of_posSemidef_ae
    (ha_psd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), 0 ≤ (a x).toQuadraticForm' ξ)
    (w : TauCeti.W1p0 volume Ω 2) :
    0 ≤ TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p volume Ω 2)
      (w : TauCeti.W1p volume Ω 2) := by
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]; refine integral_nonneg_of_ae ?_
  filter_upwards [ha_psd] with x hx
  simpa [TauCeti.PDE.matrixBilinearForm_apply, Matrix.toQuadraticForm'_apply] using
    hx (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x)

section CourantAux

variable {mu : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [mu.IsAddHaarMeasure]

private lemma energyFormH1_sub_right
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (mu.restrict Ω))
    (u v w : TauCeti.W1p mu Ω 2) :
    TauCeti.PDE.energyFormH1 a 0 0 u (v - w) =
      TauCeti.PDE.energyFormH1 a 0 0 u v - TauCeti.PDE.energyFormH1 a 0 0 u w := by
  rw [sub_eq_add_neg, TauCeti.PDE.energyFormH1_add_right (b := 0) (c := 0) hcoeff,
    ← neg_one_smul ℝ w, TauCeti.PDE.energyFormH1_smul_right, neg_one_mul, ← sub_eq_add_neg]

private lemma energyFormH1_sum_left {ι : Type*} (s : Finset ι)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (mu.restrict Ω))
    (f : ι → TauCeti.W1p mu Ω 2) (v : TauCeti.W1p mu Ω 2) :
    TauCeti.PDE.energyFormH1 a 0 0 (∑ i ∈ s, f i) v =
      ∑ i ∈ s, TauCeti.PDE.energyFormH1 a 0 0 (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, TauCeti.PDE.energyFormH1_add_left (b := 0) (c := 0) hcoeff,
      ih, Finset.sum_insert hi]

private lemma energyFormH1_sum_right {ι : Type*} (s : Finset ι)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (mu.restrict Ω))
    (u : TauCeti.W1p mu Ω 2) (f : ι → TauCeti.W1p mu Ω 2) :
    TauCeti.PDE.energyFormH1 a 0 0 u (∑ i ∈ s, f i) =
      ∑ i ∈ s, TauCeti.PDE.energyFormH1 a 0 0 u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, TauCeti.PDE.energyFormH1_add_right (b := 0) (c := 0) hcoeff,
      ih, Finset.sum_insert hi]

private lemma energyFormH1_sum_u_aux
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (mu.restrict Ω))
    (kappa : ℕ → ℝ) (u : ℕ → TauCeti.W1p0 mu Ω 2)
    (hu_diag : ∀ k, TauCeti.PDE.energyFormH1 a 0 0
      (u k : TauCeti.W1p mu Ω 2) (u k : TauCeti.W1p mu Ω 2) = kappa k)
    (hu_orth : ∀ {j k}, j ≠ k → TauCeti.PDE.energyFormH1 a 0 0
      (u j : TauCeti.W1p mu Ω 2) (u k : TauCeti.W1p mu Ω 2) = 0)
    (s : Finset ℕ) (c : ℕ → ℝ) :
    TauCeti.PDE.energyFormH1 a 0 0
      ((∑ j ∈ s, c j • u j : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2)
      ((∑ j ∈ s, c j • u j : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2) =
      ∑ j ∈ s, kappa j * c j ^ 2 := by
  simp only [Submodule.coe_sum, Submodule.coe_smul]; rw [energyFormH1_sum_left s hcoeff]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [TauCeti.PDE.energyFormH1_smul_left, energyFormH1_sum_right s hcoeff, Finset.sum_eq_single j]
  · rw [TauCeti.PDE.energyFormH1_smul_right, hu_diag j]; ring
  · intro i _ hij; rw [TauCeti.PDE.energyFormH1_smul_right, hu_orth (Ne.symm hij), mul_zero]
  · intro hj_not; exact False.elim (hj_not hj)

private lemma sum_kappa_inner_sq_le_aux
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (mu.restrict Ω))
    (hsymm : ∀ u v : TauCeti.W1p0 mu Ω 2,
      TauCeti.PDE.energyFormH1 a 0 0 (u : TauCeti.W1p mu Ω 2) (v : TauCeti.W1p mu Ω 2) =
      TauCeti.PDE.energyFormH1 a 0 0 (v : TauCeti.W1p mu Ω 2) (u : TauCeti.W1p mu Ω 2))
    (hnonneg : ∀ v : TauCeti.W1p0 mu Ω 2,
      0 ≤ TauCeti.PDE.energyFormH1 a 0 0 (v : TauCeti.W1p mu Ω 2) (v : TauCeti.W1p mu Ω 2))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))))
    (kappa : ℕ → ℝ) (u : ℕ → TauCeti.W1p0 mu Ω 2)
    (hu_diag : ∀ k, TauCeti.PDE.energyFormH1 a 0 0
      (u k : TauCeti.W1p mu Ω 2) (u k : TauCeti.W1p mu Ω 2) = kappa k)
    (hu_orth : ∀ {j k}, j ≠ k → TauCeti.PDE.energyFormH1 a 0 0
      (u j : TauCeti.W1p mu Ω 2) (u k : TauCeti.W1p mu Ω 2) = 0)
    (hweak : ∀ (k : ℕ) (v : TauCeti.W1p0 mu Ω 2),
      TauCeti.PDE.energyFormH1 a 0 0 (u k : TauCeti.W1p mu Ω 2) (v : TauCeti.W1p mu Ω 2) =
        kappa k * ⟪basis k, TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2)⟫_ℝ)
    (w : TauCeti.W1p0 mu Ω 2) (N : ℕ) :
    (∑ j ∈ Finset.range N,
      kappa j * ⟪basis j, TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2)⟫_ℝ ^ 2) ≤
      TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p mu Ω 2) (w : TauCeti.W1p mu Ω 2) := by
  let c : ℕ → ℝ := fun j ↦ ⟪basis j, TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2)⟫_ℝ
  let sN : TauCeti.W1p0 mu Ω 2 := ∑ j ∈ Finset.range N, c j • u j
  have h_sN_w : TauCeti.PDE.energyFormH1 a 0 0 (sN : TauCeti.W1p mu Ω 2) (w : TauCeti.W1p mu Ω 2) =
      ∑ j ∈ Finset.range N, kappa j * c j ^ 2 := by
    simp only [sN, Submodule.coe_sum, Submodule.coe_smul]; rw [energyFormH1_sum_left _ hcoeff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TauCeti.PDE.energyFormH1_smul_left, hweak j w]
    change c j * (kappa j * c j) = kappa j * c j ^ 2; ring
  have hrem := hnonneg (w - sN)
  rw [Submodule.coe_sub, TauCeti.PDE.energyFormH1_sub_left (b := 0) (c := 0) hcoeff,
    energyFormH1_sub_right hcoeff, energyFormH1_sub_right hcoeff, (hsymm w sN).trans h_sN_w,
    h_sN_w, energyFormH1_sum_u_aux hcoeff kappa u hu_diag hu_orth (Finset.range N) c] at hrem
  exact sub_nonneg.1 (by linarith)

private lemma kappa_mul_norm_value_sq_le_of_orthog_aux
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))))
    (kappa : ℕ → ℝ) (hpos : ∀ k, 0 < kappa k) (hmono : Monotone kappa)
    (hbessel : ∀ (w : TauCeti.W1p0 mu Ω 2) (N : ℕ),
      (∑ j ∈ Finset.range N,
        kappa j * ⟪basis j, TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2)⟫_ℝ ^ 2) ≤
        TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p mu Ω 2) (w : TauCeti.W1p mu Ω 2))
    (k : ℕ) (w : TauCeti.W1p0 mu Ω 2)
    (horth : ∀ j : ℕ, j < k → ⟪basis j, TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2)⟫_ℝ = 0) :
    kappa k * ‖TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2)‖ ^ 2 ≤
      TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p mu Ω 2) (w : TauCeti.W1p mu Ω 2) := by
  set f := TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2)
  have hparseval : HasSum (fun j : ℕ ↦ ⟪basis j, f⟫_ℝ ^ 2) (‖f‖ ^ 2) := by
    have hlp : HasSum (fun j : ℕ ↦ ‖(basis.repr f : ℕ → ℝ) j‖ ^ 2) (‖basis.repr f‖ ^ 2) := by
      simpa using lp.hasSum_norm (p := 2) (by norm_num) (basis.repr f)
    rw [basis.repr.norm_map f] at hlp
    exact hlp.congr_fun fun j ↦ by rw [basis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  refine le_of_tendsto_of_tendsto (hparseval.tendsto_sum_nat.const_mul (kappa k))
    tendsto_const_nhds ?_
  filter_upwards [eventually_ge_atTop k] with N hN
  have hsum_eq : (∑ j ∈ Finset.range N, kappa k * ⟪basis j, f⟫_ℝ ^ 2) =
      ∑ j ∈ Finset.Ico k N, kappa k * ⟪basis j, f⟫_ℝ ^ 2 := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) hN,
      Finset.sum_eq_zero fun j hj ↦ by rw [horth j (Finset.mem_Ico.1 hj).2]; ring, zero_add]
  calc kappa k * ∑ j ∈ Finset.range N, ⟪basis j, f⟫_ℝ ^ 2
      = ∑ j ∈ Finset.range N, kappa k * ⟪basis j, f⟫_ℝ ^ 2 := Finset.mul_sum _ _ _
    _ = ∑ j ∈ Finset.Ico k N, kappa k * ⟪basis j, f⟫_ℝ ^ 2 := hsum_eq
    _ ≤ ∑ j ∈ Finset.Ico k N, kappa j * ⟪basis j, f⟫_ℝ ^ 2 :=
        Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_right (hmono (Finset.mem_Ico.1 hj).1) (sq_nonneg _)
    _ ≤ ∑ j ∈ Finset.range N, kappa j * ⟪basis j, f⟫_ℝ ^ 2 := by
        rw [Finset.range_eq_Ico]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le k))
          fun _ _ _ ↦ mul_nonneg (hpos _).le (sq_nonneg _)
    _ ≤ TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p mu Ω 2) (w : TauCeti.W1p mu Ω 2) :=
        hbessel w N

private lemma energyFormH1_le_kappa_of_mem_span_aux
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (mu.restrict Ω))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))))
    (kappa : ℕ → ℝ) (u : ℕ → TauCeti.W1p0 mu Ω 2)
    (hmono : Monotone kappa) (hval : ∀ k, TauCeti.W1p.value (u k : TauCeti.W1p mu Ω 2) = basis k)
    (hu_diag : ∀ k, TauCeti.PDE.energyFormH1 a 0 0
      (u k : TauCeti.W1p mu Ω 2) (u k : TauCeti.W1p mu Ω 2) = kappa k)
    (hu_orth : ∀ {j k}, j ≠ k → TauCeti.PDE.energyFormH1 a 0 0
      (u j : TauCeti.W1p mu Ω 2) (u k : TauCeti.W1p mu Ω 2) = 0)
    (k : ℕ) (w : TauCeti.W1p0 mu Ω 2)
    (hw : w ∈ Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦ u i.1)) :
    TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p mu Ω 2) (w : TauCeti.W1p mu Ω 2) ≤
      kappa k * ‖TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2)‖ ^ 2 := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hw; obtain ⟨c, rfl⟩ := hw
  let cNat : ℕ → ℝ := fun j ↦ if hj : j < k + 1 then c ⟨j, hj⟩ else 0
  have hsum_eq : (∑ i : Fin (k + 1), c i • u i.1) = ∑ j ∈ Finset.range (k + 1), cNat j • u j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ cNat j • u j)]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • u j.1) ?_
    dsimp [cNat]; exact (dite_eq_left_iff.2 fun h ↦ False.elim (h j.isLt)).symm
  rw [hsum_eq, energyFormH1_sum_u_aux hcoeff kappa u hu_diag hu_orth (Finset.range (k + 1)) cNat]
  have hval_sum : TauCeti.W1p0.valueL (∑ j ∈ Finset.range (k + 1), cNat j • u j) =
      ∑ j ∈ Finset.range (k + 1), cNat j • basis j := by
    simp only [map_sum, map_smul, TauCeti.W1p0.valueL_apply, hval]
  have hnorm_sq : ‖TauCeti.W1p.value ((∑ j ∈ Finset.range (k + 1), cNat j • u j :
      TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2)‖ ^ 2 = ∑ j ∈ Finset.range (k + 1), cNat j ^ 2 := by
    rw [← TauCeti.W1p0.valueL_apply, hval_sum, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, basis.orthonormal.1 j]; ring
    · intro i _ hij; rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        basis.orthonormal.2 (Ne.symm hij), mul_zero, mul_zero]
    · intro hj_not; exact False.elim (hj_not hj)
  rw [hnorm_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj ↦
    mul_le_mul_of_nonneg_right (hmono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) (sq_nonneg _)

private lemma kappa_anti_domain_aux
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hsub : Ω₁ ≤ Ω₂)
    (u₁ : ℕ → TauCeti.W1p0 mu Ω₁ 2) (kappa₁ : ℕ → ℝ)
    (hdim₁ : ∀ k, Module.finrank ℝ
      (Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦ u₁ i.1)) = k + 1)
    (hspan₁ : ∀ k (w : TauCeti.W1p0 mu Ω₁ 2),
      w ∈ Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦ u₁ i.1) →
      TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p mu Ω₁ 2) (w : TauCeti.W1p mu Ω₁ 2) ≤
        kappa₁ k * ‖TauCeti.W1p.value (w : TauCeti.W1p mu Ω₁ 2)‖ ^ 2)
    (hext_energy : ∀ w : TauCeti.W1p0 mu Ω₁ 2,
      TauCeti.PDE.energyFormH1 a 0 0
        (TauCeti.W1p0.extendByZeroL hsub w : TauCeti.W1p mu Ω₂ 2)
        (TauCeti.W1p0.extendByZeroL hsub w : TauCeti.W1p mu Ω₂ 2) =
        TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p mu Ω₁ 2) (w : TauCeti.W1p mu Ω₁ 2))
    (kappa₂ : ℕ → ℝ)
    (hcf₂ : ∀ {k : ℕ} {M : ℝ} (W : Submodule ℝ (TauCeti.W1p0 mu Ω₂ 2)),
      FiniteDimensional ℝ W → Module.finrank ℝ W = k + 1 →
      (∀ w ∈ W, w ≠ 0 →
        TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p mu Ω₂ 2) (w : TauCeti.W1p mu Ω₂ 2) ≤
          M * ‖TauCeti.W1p.value (w : TauCeti.W1p mu Ω₂ 2)‖ ^ 2) → kappa₂ k ≤ M)
    (k : ℕ) : kappa₂ k ≤ kappa₁ k := by
  let extMap : TauCeti.W1p0 mu Ω₁ 2 →ₗ[ℝ] TauCeti.W1p0 mu Ω₂ 2 :=
    (TauCeti.W1p0.extendByZeroL hsub).toLinearMap
  have hext_inj : Function.Injective extMap := fun x₁ x₂ heq ↦ by
    have hval := congrArg (fun u : TauCeti.W1p0 mu Ω₂ 2 ↦
      TauCeti.W1p.restrictL hsub (u : TauCeti.W1p mu Ω₂ 2)) heq
    simp only [extMap, ContinuousLinearMap.coe_coe, TauCeti.W1p0.restrictL_extendByZeroL] at hval
    exact Subtype.ext hval
  let W₁ := Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦ u₁ i.1)
  have hfin₁ : FiniteDimensional ℝ W₁ := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let W₂ : Submodule ℝ (TauCeti.W1p0 mu Ω₂ 2) := Submodule.map extMap W₁
  have hfin₂ : FiniteDimensional ℝ W₂ := Module.Finite.map W₁ extMap
  have hdim₂ : Module.finrank ℝ W₂ = k + 1 := by
    rw [← (Submodule.equivMapOfInjective extMap hext_inj W₁).finrank_eq, hdim₁ k]
  refine hcf₂ W₂ hfin₂ hdim₂ ?_; rintro w₂ ⟨w₁, hw₁, rfl⟩ _
  change TauCeti.PDE.energyFormH1 a 0 0
      (TauCeti.W1p0.extendByZeroL hsub w₁ : TauCeti.W1p mu Ω₂ 2)
      (TauCeti.W1p0.extendByZeroL hsub w₁ : TauCeti.W1p mu Ω₂ 2) ≤
    kappa₁ k * ‖TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hsub w₁ : TauCeti.W1p mu Ω₂ 2)‖ ^ 2
  rw [hext_energy w₁, TauCeti.W1p0.norm_value_extendByZeroL hsub w₁]; exact hspan₁ k w₁ hw₁

end CourantAux

/-- **Bessel energy inequality**: `∑ j < N, κⱼ ⟪eⱼ, w⟫² ≤ a(w, w)`. -/
theorem DirichletEigenData.sum_kappa_inner_sq_le (d : DirichletEigenData Ω a)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ω))
    (hsymm : ∀ u v : TauCeti.W1p0 volume Ω 2,
      TauCeti.PDE.energyFormH1 a 0 0 (u : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) =
      TauCeti.PDE.energyFormH1 a 0 0 (v : TauCeti.W1p volume Ω 2) (u : TauCeti.W1p volume Ω 2))
    (hnonneg : ∀ w : TauCeti.W1p0 volume Ω 2,
      0 ≤ TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2))
    (w : TauCeti.W1p0 volume Ω 2) (N : ℕ) :
    (∑ j ∈ Finset.range N,
      d.kappa j * ⟪d.basis j, TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)⟫_ℝ ^ 2) ≤
      TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) :=
  sum_kappa_inner_sq_le_aux hcoeff hsymm hnonneg d.basis d.kappa d.u
    d.energyFormH1_u_u d.energyFormH1_u_ne d.weak_eig w N

/-- **Courant–Fischer min-max upper bound**: if `W ≤ W^{1,2}_0(Ω)` has `finrank ℝ W = k + 1` and
`a(w, w) ≤ M ‖w‖²_{L²(Ω)}` on `W`, then `κₖ ≤ M`. -/
theorem DirichletEigenData.kappa_le_of_finrank_eq_succ (d : DirichletEigenData Ω a)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ω))
    (hsymm : ∀ u v : TauCeti.W1p0 volume Ω 2,
      TauCeti.PDE.energyFormH1 a 0 0 (u : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) =
      TauCeti.PDE.energyFormH1 a 0 0 (v : TauCeti.W1p volume Ω 2) (u : TauCeti.W1p volume Ω 2))
    (hnonneg : ∀ w : TauCeti.W1p0 volume Ω 2,
      0 ≤ TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2))
    {k : ℕ} {M : ℝ} (W : Submodule ℝ (TauCeti.W1p0 volume Ω 2))
    [FiniteDimensional ℝ W] (hdim : Module.finrank ℝ W = k + 1)
    (hbound : ∀ w ∈ W, w ≠ 0 →
      TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) ≤
        M * ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ^ 2) :
    d.kappa k ≤ M := by
  let proj : W →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun w i ↦ ⟪d.basis i.1, TauCeti.W1p0.valueL w.1⟫_ℝ
      map_add' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.add_apply, Submodule.coe_add, map_add, inner_add_right]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Submodule.coe_smul, map_smul,
          inner_smul_right] }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker proj) := by
    have hrange_le : Module.finrank ℝ (LinearMap.range proj) ≤ k := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range proj)
    have hrank_null :=
      LinearMap.finrank_range_add_finrank_ker (K := ℝ) (V := ↥W) (V₂ := Fin k → ℝ) proj
    omega
  have hker_ne : LinearMap.ker proj ≠ ⊥ := fun hbot ↦ by
    have h0 : Module.finrank ℝ (LinearMap.ker proj) = 0 :=
      (congrArg (fun S : Submodule ℝ ↥W ↦ Module.finrank ℝ S) hbot).trans (finrank_bot ℝ ↥W)
    omega
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hu₀_ne : w₀.1 ≠ 0 := fun h0 ↦ hw₀_ne (Subtype.ext h0)
  have horth : ∀ j : ℕ, j < k →
      ⟪d.basis j, TauCeti.W1p.value (w₀.1 : TauCeti.W1p volume Ω 2)⟫_ℝ = 0 := fun j hj ↦ by
    rw [← TauCeti.W1p0.valueL_apply]; exact congrFun (LinearMap.mem_ker.1 hw₀_mem) ⟨j, hj⟩
  have hval_ne : TauCeti.W1p.value (w₀.1 : TauCeti.W1p volume Ω 2) ≠ 0 := by
    intro hzero; apply hu₀_ne; refine Subtype.ext (TauCeti.W1p.ext_value (hzero.trans ?_))
    rw [← TauCeti.W1p0.valueL_apply, map_zero]
  have hnorm_pos : 0 < ‖TauCeti.W1p.value (w₀.1 : TauCeti.W1p volume Ω 2)‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.2 hval_ne)
  have hlow := kappa_mul_norm_value_sq_le_of_orthog_aux d.basis d.kappa d.kappa_pos d.kappa_mono
    (d.sum_kappa_inner_sq_le hcoeff hsymm hnonneg) k w₀.1 horth
  exact (mul_le_mul_iff_of_pos_right hnorm_pos).1 (hlow.trans (hbound w₀.1 w₀.2 hu₀_ne))

/-- Dimension of `span {d.u 0, …, d.u k}` in `W^{1,2}_0(Ω)`. -/
theorem DirichletEigenData.finrank_span_u_range_succ (d : DirichletEigenData Ω a) (k : ℕ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦ d.u i.1)) = k + 1 := by
  have hf : LinearIndependent ℝ (fun i : Fin (k + 1) ↦ d.u i.1) :=
    d.u_linearIndependent.comp Fin.val Fin.val_injective
  rw [finrank_span_eq_card hf, Fintype.card_fin]

/-- **Courant–Fischer min-max attainment**: on `W₀ = span {d.u 0, …, d.u k}`,
`a(w, w) ≤ κₖ ‖w‖²_{L²(Ω)}`. -/
theorem DirichletEigenData.energyFormH1_le_kappa_of_mem_span (d : DirichletEigenData Ω a)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ω))
    (k : ℕ) (w : TauCeti.W1p0 volume Ω 2)
    (hw : w ∈ Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦ d.u i.1)) :
    TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) ≤
      d.kappa k * ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ^ 2 :=
  energyFormH1_le_kappa_of_mem_span_aux hcoeff d.basis d.kappa d.u d.kappa_mono d.value_u
    d.energyFormH1_u_u d.energyFormH1_u_ne k w hw

/-- Any two `DirichletEigenData` packages for `(Ω, a)` have identical eigenvalue sequences. -/
theorem DirichletEigenData.kappa_eq_of_dirichletEigenData (d₁ d₂ : DirichletEigenData Ω a)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ω))
    (hsymm : ∀ u v : TauCeti.W1p0 volume Ω 2,
      TauCeti.PDE.energyFormH1 a 0 0 (u : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) =
      TauCeti.PDE.energyFormH1 a 0 0 (v : TauCeti.W1p volume Ω 2) (u : TauCeti.W1p volume Ω 2))
    (hnonneg : ∀ w : TauCeti.W1p0 volume Ω 2,
      0 ≤ TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p volume Ω 2)
        (w : TauCeti.W1p volume Ω 2)) :
    d₁.kappa = d₂.kappa := by
  ext k; refine le_antisymm ?_ ?_
  · let W₂ := Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦ d₂.u i.1)
    have : FiniteDimensional ℝ W₂ := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    exact d₁.kappa_le_of_finrank_eq_succ hcoeff hsymm hnonneg W₂ (d₂.finrank_span_u_range_succ k)
      fun w hw _ ↦ d₂.energyFormH1_le_kappa_of_mem_span hcoeff k w hw
  · let W₁ := Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦ d₁.u i.1)
    have : FiniteDimensional ℝ W₁ := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    exact d₂.kappa_le_of_finrank_eq_succ hcoeff hsymm hnonneg W₁ (d₁.finrank_span_u_range_succ k)
      fun w hw _ ↦ d₁.energyFormH1_le_kappa_of_mem_span hcoeff k w hw

/-- Canonicity of `rieszSum` across any two `DirichletEigenData` packages for `(Ω, a)`. -/
theorem rieszSum_eq_of_dirichletEigenData (d₁ d₂ : DirichletEigenData Ω a)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ω))
    (hsymm : ∀ u v : TauCeti.W1p0 volume Ω 2,
      TauCeti.PDE.energyFormH1 a 0 0 (u : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) =
      TauCeti.PDE.energyFormH1 a 0 0 (v : TauCeti.W1p volume Ω 2) (u : TauCeti.W1p volume Ω 2))
    (hnonneg : ∀ w : TauCeti.W1p0 volume Ω 2,
      0 ≤ TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2))
    (lam : ℝ) : rieszSum d₁.kappa lam = rieszSum d₂.kappa lam := by
  rw [d₁.kappa_eq_of_dirichletEigenData d₂ hcoeff hsymm hnonneg]

/-- Zero-extension `W^{1,2}_0(Ω₁) → W^{1,2}_0(Ω₂)` preserves `energyFormH1 a 0 0`. -/
theorem energyFormH1_extendByZeroL {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hsub : Ω₁ ≤ Ω₂) (u v : TauCeti.W1p0 volume Ω₁ 2) :
    TauCeti.PDE.energyFormH1 a 0 0
      (TauCeti.W1p0.extendByZeroL hsub u : TauCeti.W1p volume Ω₂ 2)
      (TauCeti.W1p0.extendByZeroL hsub v : TauCeti.W1p volume Ω₂ 2) =
      TauCeti.PDE.energyFormH1 a 0 0 (u : TauCeti.W1p volume Ω₁ 2)
        (v : TauCeti.W1p volume Ω₁ 2) := by
  let S₁ : Set (EuclideanSpace ℝ (Fin (n + 1))) := Ω₁
  have hg_ae (w : TauCeti.W1p0 volume Ω₁ 2) : (TauCeti.W1p.gradient
      (TauCeti.W1p0.extendByZeroL hsub w : TauCeti.W1p volume Ω₂ 2) :
        EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict Ω₂]
      S₁.indicator (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω₁ 2) :
        EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [TauCeti.W1p0.gradient_extendByZeroL hsub]; exact TauCeti.coeFn_extendByZeroLpₗᵢ _ _ _ _
  have hae : (fun x ↦ TauCeti.PDE.matrixBilinearForm (a x)
      (TauCeti.W1p.gradient (TauCeti.W1p0.extendByZeroL hsub v : TauCeti.W1p volume Ω₂ 2) x)
      (TauCeti.W1p.gradient (TauCeti.W1p0.extendByZeroL hsub u : TauCeti.W1p volume Ω₂ 2) x))
      =ᵐ[volume.restrict Ω₂]
      S₁.indicator fun x ↦ TauCeti.PDE.matrixBilinearForm (a x)
        (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω₁ 2) x)
        (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω₁ 2) x) := by
    filter_upwards [hg_ae u, hg_ae v] with x hxu hxv
    refine (congrArg₂ (fun u v ↦ TauCeti.PDE.matrixBilinearForm (a x) u v) hxv hxu).trans ?_
    by_cases hx : x ∈ S₁
    · simp only [hx, Set.indicator_of_mem]
    · simp only [hx, not_false_eq_true, Set.indicator_of_notMem,
        TauCeti.PDE.matrixBilinearForm_apply, WithLp.ofLp_zero, zero_dotProduct]
  refine (TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral a
    (TauCeti.W1p0.extendByZeroL hsub u : TauCeti.W1p volume Ω₂ 2)
    (TauCeti.W1p0.extendByZeroL hsub v : TauCeti.W1p volume Ω₂ 2)).trans ?_
  refine (integral_congr_ae hae).trans
    ((MeasureTheory.integral_indicator Ω₁.isOpen.measurableSet).trans ?_)
  refine (congrArg (fun μ ↦ ∫ x, TauCeti.PDE.matrixBilinearForm (a x)
      (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω₁ 2) x)
      (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω₁ 2) x) ∂μ)
    (Measure.restrict_restrict_of_subset hsub)).trans ?_
  exact (TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral a
    (u : TauCeti.W1p volume Ω₁ 2) (v : TauCeti.W1p volume Ω₁ 2)).symm

/-- **Domain antitonicity of Dirichlet eigenvalues**: if `Ω₁ ≤ Ω₂`, then `κₖ(Ω₂) ≤ κₖ(Ω₁)`. -/
theorem dirichletEigenData_kappa_anti_domain
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hsub : Ω₁ ≤ Ω₂)
    (d₁ : DirichletEigenData Ω₁ a) (d₂ : DirichletEigenData Ω₂ a)
    (hcoeff₁ : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ω₁))
    (hcoeff₂ : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ω₂))
    (hsymm₂ : ∀ u v : TauCeti.W1p0 volume Ω₂ 2,
      TauCeti.PDE.energyFormH1 a 0 0 (u : TauCeti.W1p volume Ω₂ 2) (v : TauCeti.W1p volume Ω₂ 2) =
      TauCeti.PDE.energyFormH1 a 0 0 (v : TauCeti.W1p volume Ω₂ 2) (u : TauCeti.W1p volume Ω₂ 2))
    (hnonneg₂ : ∀ w : TauCeti.W1p0 volume Ω₂ 2,
      0 ≤ TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p volume Ω₂ 2)
        (w : TauCeti.W1p volume Ω₂ 2))
    (k : ℕ) : d₂.kappa k ≤ d₁.kappa k :=
  kappa_anti_domain_aux hsub d₁.u d₁.kappa d₁.finrank_span_u_range_succ
    (d₁.energyFormH1_le_kappa_of_mem_span hcoeff₁) (fun w ↦ energyFormH1_extendByZeroL hsub w w)
    d₂.kappa (fun W _ hdim hb ↦ d₂.kappa_le_of_finrank_eq_succ hcoeff₂ hsymm₂ hnonneg₂ W hdim hb) k

/-- **Domain monotonicity of Dirichlet Riesz means**: if `Ω₁ ≤ Ω₂`, then
`rieszSum d₁.kappa lam ≤ rieszSum d₂.kappa lam`. -/
theorem rieszSum_mono_domain
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hsub : Ω₁ ≤ Ω₂)
    (d₁ : DirichletEigenData Ω₁ a) (d₂ : DirichletEigenData Ω₂ a)
    (hcoeff₁ : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ω₁))
    (hcoeff₂ : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ω₂))
    (hsymm₂ : ∀ u v : TauCeti.W1p0 volume Ω₂ 2,
      TauCeti.PDE.energyFormH1 a 0 0 (u : TauCeti.W1p volume Ω₂ 2) (v : TauCeti.W1p volume Ω₂ 2) =
      TauCeti.PDE.energyFormH1 a 0 0 (v : TauCeti.W1p volume Ω₂ 2) (u : TauCeti.W1p volume Ω₂ 2))
    (hnonneg₂ : ∀ w : TauCeti.W1p0 volume Ω₂ 2,
      0 ≤ TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p volume Ω₂ 2)
        (w : TauCeti.W1p volume Ω₂ 2))
    (lam : ℝ) : rieszSum d₁.kappa lam ≤ rieszSum d₂.kappa lam :=
  rieszSum_anti_kappa d₂.kappa_tendsto
    (dirichletEigenData_kappa_anti_domain hsub d₁ d₂ hcoeff₁ hcoeff₂ hsymm₂ hnonneg₂) lam

end CourantFischer

/-! ### Complexification, Berezin trace, and energy-space Jensen lower bound -/

section BerezinAndJensen

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- Isometric real-linear embedding `Lp ℝ 2 ν →L[ℝ] Lp ℂ 2 ν` induced by `(↑) : ℝ → ℂ`. -/
def lpOfReal {α : Type*} [MeasurableSpace α] (ν : Measure α) : Lp ℝ 2 ν →L[ℝ] Lp ℂ 2 ν :=
  Complex.ofRealCLM.compLpL 2 ν

/-- Definitional unfolding of `lpOfReal`. -/
theorem lpOfReal_def {α : Type*} [MeasurableSpace α] (ν : Measure α) :
    lpOfReal ν = Complex.ofRealCLM.compLpL 2 ν := by
  rfl

/-- Almost-everywhere evaluation of `lpOfReal ν g`. -/
theorem coeFn_lpOfReal {α : Type*} [MeasurableSpace α] (ν : Measure α) (g : Lp ℝ 2 ν) :
    (lpOfReal ν g : α → ℂ) =ᵐ[ν] fun x ↦ (g x : ℂ) := by
  dsimp only [lpOfReal]
  exact (Complex.ofRealCLM.coeFn_compLpL g).mono fun _ h ↦ h.trans (Complex.ofRealCLM_apply _)

/-- Real-part projection `Lp ℂ 2 ν →L[ℝ] Lp ℝ 2 ν`. -/
@[expose]
def lpRe {α : Type*} [MeasurableSpace α] (ν : Measure α) : Lp ℂ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  Complex.reCLM.compLpL 2 ν

/-- Definitional unfolding of `lpRe`. -/
theorem lpRe_def {α : Type*} [MeasurableSpace α] (ν : Measure α) :
    lpRe ν = Complex.reCLM.compLpL 2 ν :=
  rfl

/-- Almost-everywhere evaluation of `lpRe ν f`. -/
theorem coeFn_lpRe {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : Lp ℂ 2 ν) :
    (lpRe ν f : α → ℝ) =ᵐ[ν] fun x ↦ (f x).re := by
  dsimp only [lpRe]
  exact (Complex.reCLM.coeFn_compLpL f).mono fun _ h ↦ h.trans (Complex.reCLM_apply _)

/-- Imaginary-part projection `Lp ℂ 2 ν →L[ℝ] Lp ℝ 2 ν`. -/
@[expose]
def lpIm {α : Type*} [MeasurableSpace α] (ν : Measure α) : Lp ℂ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  Complex.imCLM.compLpL 2 ν

/-- Definitional unfolding of `lpIm`. -/
theorem lpIm_def {α : Type*} [MeasurableSpace α] (ν : Measure α) :
    lpIm ν = Complex.imCLM.compLpL 2 ν :=
  rfl

/-- Almost-everywhere evaluation of `lpIm ν f`. -/
theorem coeFn_lpIm {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : Lp ℂ 2 ν) :
    (lpIm ν f : α → ℝ) =ᵐ[ν] fun x ↦ (f x).im := by
  dsimp only [lpIm]
  exact (Complex.imCLM.coeFn_compLpL f).mono fun _ h ↦ h.trans (Complex.imCLM_apply _)

/-- Every `f : Lp ℂ 2 ν` decomposes as `lpOfReal ν (lpRe ν f) + I • lpOfReal ν (lpIm ν f)`. -/
theorem lpOfReal_re_add_I_smul_lpIm {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (f : Lp ℂ 2 ν) : lpOfReal ν (lpRe ν f) + Complex.I • lpOfReal ν (lpIm ν f) = f := by
  dsimp only [lpOfReal, lpRe, lpIm]; refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLpL 2 ν (Complex.reCLM.compLpL 2 ν f))
      (Complex.I • Complex.ofRealCLM.compLpL 2 ν (Complex.imCLM.compLpL 2 ν f)),
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLpL 2 ν (Complex.imCLM.compLpL 2 ν f)),
    Complex.ofRealCLM.coeFn_compLpL (Complex.reCLM.compLpL 2 ν f),
    Complex.ofRealCLM.coeFn_compLpL (Complex.imCLM.compLpL 2 ν f),
    Complex.reCLM.coeFn_compLpL f, Complex.imCLM.coeFn_compLpL f]
    with x hadd hsmul hof_re hof_im hre him
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hof_re, hof_im, hre, him]
  simp only [Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
    mul_comm Complex.I, Complex.re_add_im]

/-- Complex inner product of real-valued `L²` functions agrees with their real inner product. -/
theorem inner_lpOfReal_lpOfReal {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (g h : Lp ℝ 2 ν) : ⟪lpOfReal ν g, lpOfReal ν h⟫_ℂ = (⟪g, h⟫_ℝ : ℂ) := by
  dsimp only [lpOfReal]; rw [L2.inner_def, L2.inner_def]
  have hpt : (fun x : α ↦ ⟪(Complex.ofRealCLM.compLpL 2 ν g : α → ℂ) x,
        (Complex.ofRealCLM.compLpL 2 ν h : α → ℂ) x⟫_ℂ) =ᵐ[ν]
      fun x : α ↦ Complex.ofRealCLM (⟪(g : α → ℝ) x, (h : α → ℝ) x⟫_ℝ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL g, Complex.ofRealCLM.coeFn_compLpL h]
      with x hxg hxh
    rw [hxg, hxh]; simp [RCLike.inner_apply, mul_comm]
  rw [integral_congr_ae hpt]
  exact Complex.ofRealCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℝ) g h)

/-- `lpOfReal ν` preserves `L²` norms. -/
@[simp]
theorem norm_lpOfReal {α : Type*} [MeasurableSpace α] (ν : Measure α) (g : Lp ℝ 2 ν) :
    ‖lpOfReal ν g‖ = ‖g‖ := by
  have hsq : ‖lpOfReal ν g‖ ^ 2 = ‖g‖ ^ 2 := by
    have h := congrArg Complex.re (inner_lpOfReal_lpOfReal ν g g)
    rw [inner_self_eq_norm_sq_to_K, real_inner_self_eq_norm_sq] at h
    rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.ofReal_re] at h
    exact h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Decomposition `⟪lpOfReal ν g, f⟫_ℂ = ⟪g, lpRe ν f⟫_ℝ + I * ⟪g, lpIm ν f⟫_ℝ`. -/
theorem inner_lpOfReal_left {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (g : Lp ℝ 2 ν) (f : Lp ℂ 2 ν) :
    ⟪lpOfReal ν g, f⟫_ℂ = (⟪g, lpRe ν f⟫_ℝ : ℂ) + Complex.I * (⟪g, lpIm ν f⟫_ℝ : ℂ) := by
  conv_lhs => rw [← lpOfReal_re_add_I_smul_lpIm ν f]
  rw [inner_add_right, inner_smul_right, inner_lpOfReal_lpOfReal, inner_lpOfReal_lpOfReal]

/-- Squared modulus `‖⟪lpOfReal ν g, f⟫_ℂ‖ ^ 2 = ⟪g, lpRe ν f⟫_ℝ ^ 2 + ⟪g, lpIm ν f⟫_ℝ ^ 2`. -/
theorem norm_sq_inner_lpOfReal_left {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (g : Lp ℝ 2 ν) (f : Lp ℂ 2 ν) :
    ‖⟪lpOfReal ν g, f⟫_ℂ‖ ^ 2 = ⟪g, lpRe ν f⟫_ℝ ^ 2 + ⟪g, lpIm ν f⟫_ℝ ^ 2 := by
  rw [inner_lpOfReal_left, Complex.sq_norm, Complex.normSq_apply]; simp [sq]

/-- Complexified Dirichlet eigenbasis `basisℂ : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict Ω))`. -/
def DirichletEigenData.basisℂ (d : DirichletEigenData Ω a) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) := by
  set ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
  refine HilbertBasis.mk (v := fun k ↦ lpOfReal ν (d.basis k)) ?_ ?_
  · rw [orthonormal_iff_ite]; intro i j; rw [inner_lpOfReal_lpOfReal]
    by_cases hij : i = j
    · subst hij; rw [real_inner_self_eq_norm_sq, d.basis.orthonormal.1 i]; simp
    · rw [d.basis.orthonormal.2 hij, ite_eq_right_iff.2 (fun h ↦ False.elim (hij h))]; simp
  · rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]; intro f hf
    have horth (k : ℕ) : ⟪lpOfReal ν (d.basis k), f⟫_ℂ = 0 := hf _ (Submodule.subset_span ⟨k, rfl⟩)
    have hre_zero : lpRe ν f = 0 := by
      refine d.basis.repr.map_eq_zero_iff.1 (lp.ext (funext fun k ↦ ?_))
      rw [HilbertBasis.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply]
      have h := congrArg Complex.re (horth k); rw [inner_lpOfReal_left] at h; simpa using h
    have him_zero : lpIm ν f = 0 := by
      refine d.basis.repr.map_eq_zero_iff.1 (lp.ext (funext fun k ↦ ?_))
      rw [HilbertBasis.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply]
      have h := congrArg Complex.im (horth k); rw [inner_lpOfReal_left] at h; simpa using h
    rw [← lpOfReal_re_add_I_smul_lpIm ν f, hre_zero, him_zero]; simp

/-- Evaluation of `d.basisℂ` at index `k`. -/
@[simp]
theorem DirichletEigenData.basisℂ_apply (d : DirichletEigenData Ω a) (k : ℕ) :
    d.basisℂ k =
      lpOfReal (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (d.basis k) := by
  simp [DirichletEigenData.basisℂ]

/-- Finite-rank positive trace-class spectral multiplier `(lam - L)_+` on `L²(Ω; ℂ)`. -/
def spectralRieszOp (d : DirichletEigenData Ω a) (lam : ℝ) :
    Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℂ]
      Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  ∑ k ∈ (finite_setOf_lt_of_tendsto d.kappa_tendsto lam).toFinset,
    ((max (lam - d.kappa k) 0 : ℝ) : ℂ) •
      InnerProductSpace.rankOne ℂ (d.basisℂ k) (d.basisℂ k)

/-- Pointwise evaluation of `spectralRieszOp d lam`. -/
theorem spectralRieszOp_apply (d : DirichletEigenData Ω a) (lam : ℝ)
    (f : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    spectralRieszOp d lam f =
      ∑ k ∈ (finite_setOf_lt_of_tendsto d.kappa_tendsto lam).toFinset,
        ((max (lam - d.kappa k) 0 : ℝ) : ℂ) • ⟪d.basisℂ k, f⟫_ℂ • d.basisℂ k := by
  simp only [spectralRieszOp, sum_apply, smul_apply, InnerProductSpace.rankOne_apply]

/-- `spectralRieszOp d lam` belongs to the trace-class ideal on `L²(Ω; ℂ)`. -/
theorem spectralRieszOp_mem_traceClass (d : DirichletEigenData Ω a) (lam : ℝ) :
    spectralRieszOp d lam ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
        (Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))).finiteSubmodule :=
  Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (ContinuousLinearMap.rankOne_mem_traceClass (d.basisℂ k) (d.basisℂ k))

/-- `spectralRieszOp d lam` is a positive self-adjoint operator on `L²(Ω; ℂ)`. -/
theorem spectralRieszOp_isPositive (d : DirichletEigenData Ω a) (lam : ℝ) :
    (spectralRieszOp d lam).IsPositive := by
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · change ⟪spectralRieszOp d lam u, v⟫_ℂ = ⟪u, spectralRieszOp d lam v⟫_ℂ
    rw [spectralRieszOp_apply, spectralRieszOp_apply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      Complex.conj_ofReal, inner_conj_symm]; ring
  · change 0 ≤ RCLike.re ⟪spectralRieszOp d lam u, u⟫_ℂ
    rw [spectralRieszOp_apply, sum_inner, map_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [inner_smul_left, inner_smul_left, Complex.conj_ofReal, ← inner_conj_symm (d.basisℂ k) u,
      mul_comm (starRingEnd ℂ _), Complex.mul_conj, ← Complex.ofReal_mul]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    exact mul_nonneg (le_max_right _ _) (Complex.normSq_nonneg _)

/-- Operator trace of `spectralRieszOp d lam` equals `(rieszSum d.kappa lam : ℂ)`. -/
theorem spectralRieszOp_operatorTrace (d : DirichletEigenData Ω a) (lam : ℝ) :
    (spectralRieszOp d lam).operatorTrace = (rieszSum d.kappa lam : ℂ) := by
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      (spectralRieszOp_mem_traceClass d lam) d.basisℂ,
    rieszSum_eq_sum_finset_of_tendsto d.kappa_tendsto lam, Complex.ofReal_sum]
  set s := (finite_setOf_lt_of_tendsto d.kappa_tendsto lam).toFinset
  rw [tsum_eq_sum (s := s)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [spectralRieszOp_apply, inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        d.basisℂ.orthonormal.1 k]
      have hlt : d.kappa k < lam := (Finite.mem_toFinset _).1 hk
      simp [max_eq_left (sub_nonneg.2 hlt.le)]
    · intro j _ hjk; simp only [inner_smul_right, d.basisℂ.orthonormal.2 (Ne.symm hjk), mul_zero]
    · intro hk_not; exact False.elim (hk_not hk)
  · intro k hk; rw [spectralRieszOp_apply, inner_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [inner_smul_right, d.basisℂ.orthonormal.2 (fun h : k = j ↦ hk (h ▸ hj)), mul_zero]

/-- **Berezin trace representation**: for any overfilling family `e` with respect to `μ`,
`rieszSum d.kappa lam = ∫ x, ∑' k, max (lam - d.kappa k) 0 * ‖⟪d.basisℂ k, e x⟫_ℂ‖² ∂μ`. -/
theorem rieszSum_eq_integral_of_isOverfilling
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {e : α → Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (he : InnerProductSpace.IsOverfilling ℂ μ e) (d : DirichletEigenData Ω a) (lam : ℝ) :
    rieszSum d.kappa lam =
      ∫ x, ∑' k : ℕ, max (lam - d.kappa k) 0 * ‖⟪d.basisℂ k, e x⟫_ℂ‖ ^ 2 ∂μ := by
  let Hℂ := Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
  have huniv : closure (Submodule.span ℂ (Set.range (d.basisℂ : ℕ → Hℂ)) : Set Hℂ) = Set.univ := by
    simpa only [Submodule.topologicalClosure_coe, Submodule.top_coe] using
      congrArg (SetLike.coe : Submodule ℂ Hℂ → Set Hℂ) d.basisℂ.dense_span
  have hsep : TopologicalSpace.SeparableSpace Hℂ := TopologicalSpace.isSeparable_univ_iff.1
    (huniv ▸ (Set.countable_range (d.basisℂ : ℕ → Hℂ)).isSeparable.span.closure)
  have htrace := (he.operatorTrace_eq_integral_of_isPositive
    (spectralRieszOp_isPositive d lam) (spectralRieszOp_mem_traceClass d lam)).2
  rw [spectralRieszOp_operatorTrace] at htrace
  set s := (finite_setOf_lt_of_tendsto d.kappa_tendsto lam).toFinset
  have hpoint (x : α) : ⟪e x, spectralRieszOp d lam (e x)⟫_ℂ =
      Complex.ofRealCLM (∑' k : ℕ, max (lam - d.kappa k) 0 * ‖⟪d.basisℂ k, e x⟫_ℂ‖ ^ 2) := by
    rw [spectralRieszOp_apply, inner_sum, tsum_eq_sum (s := s), map_sum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right, inner_smul_right, ← inner_conj_symm (d.basisℂ k) (e x),
        mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofRealCLM_apply, ← Complex.ofReal_mul, ← Complex.star_def, norm_star]
    · intro k hk
      have hge : lam ≤ d.kappa k := not_lt.1 fun hlt ↦ hk ((Finite.mem_toFinset _).2 hlt)
      simp [max_eq_right (sub_nonpos.2 hge)]
  have hint_inner : Integrable (fun x : α ↦
      ∑' k : ℕ, max (lam - d.kappa k) 0 * ‖⟪d.basisℂ k, e x⟫_ℂ‖ ^ 2) μ := by
    have h1 := he.integrable_inner_apply_of_mem_traceClass (spectralRieszOp_mem_traceClass d lam)
    simp_rw [hpoint] at h1
    simpa only [Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.integrable_comp h1
  simp_rw [hpoint] at htrace
  exact Complex.ofReal_inj.1 (htrace.trans (Complex.ofRealCLM.integral_comp_comm hint_inner))

section ParsevalEnergy

variable {mu : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [mu.IsAddHaarMeasure]

private lemma energyFormH1_sub_self
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (mu.restrict Ω))
    (x y : TauCeti.W1p mu Ω 2) :
    TauCeti.PDE.energyFormH1 a 0 0 (x - y) (x - y) =
      TauCeti.PDE.energyFormH1 a 0 0 x x - TauCeti.PDE.energyFormH1 a 0 0 x y -
        (TauCeti.PDE.energyFormH1 a 0 0 y x - TauCeti.PDE.energyFormH1 a 0 0 y y) := by
  rw [TauCeti.PDE.energyFormH1_sub_left (b := 0) (c := 0) hcoeff,
    energyFormH1_sub_right hcoeff, energyFormH1_sub_right hcoeff]

private lemma cauchySeq_gradient_partial_sum
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (mu.restrict Ω))
    (hsymm : ∀ u v : TauCeti.W1p0 mu Ω 2,
      TauCeti.PDE.energyFormH1 a 0 0 (u : TauCeti.W1p mu Ω 2) (v : TauCeti.W1p mu Ω 2) =
      TauCeti.PDE.energyFormH1 a 0 0 (v : TauCeti.W1p mu Ω 2) (u : TauCeti.W1p mu Ω 2))
    (kappa : ℕ → ℝ) (u : ℕ → TauCeti.W1p0 mu Ω 2) (c : ℕ → ℝ)
    (hsum_bdd : Summable fun j : ℕ ↦ kappa j * c j ^ 2)
    (hu_diag : ∀ k, TauCeti.PDE.energyFormH1 a 0 0
      (u k : TauCeti.W1p mu Ω 2) (u k : TauCeti.W1p mu Ω 2) = kappa k)
    (hu_orth : ∀ {j k}, j ≠ k → TauCeti.PDE.energyFormH1 a 0 0
      (u j : TauCeti.W1p mu Ω 2) (u k : TauCeti.W1p mu Ω 2) = 0)
    {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hc₀ : ∀ v : TauCeti.W1p0 mu Ω 2, c₀ * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Ω 2)‖ ^ 2 ≤
      TauCeti.PDE.energyFormH1 a 0 0 (v : TauCeti.W1p mu Ω 2) (v : TauCeti.W1p mu Ω 2))
    (s : ℕ → TauCeti.W1p0 mu Ω 2) (hs_def : ∀ N, s N = ∑ j ∈ Finset.range N, c j • u j) :
    CauchySeq (fun N : ℕ ↦ TauCeti.W1p.gradient (s N : TauCeti.W1p mu Ω 2)) := by
  let gSeq : ℕ → Lp (EuclideanSpace ℝ (Fin (n + 1))) 2 (mu.restrict Ω) :=
    fun N ↦ TauCeti.W1p.gradient (s N : TauCeti.W1p mu Ω 2)
  have h_s_inner {M N : ℕ} (hMN : M ≤ N) :
      TauCeti.PDE.energyFormH1 a 0 0
        (s M : TauCeti.W1p mu Ω 2) (s N : TauCeti.W1p mu Ω 2) =
        ∑ j ∈ Finset.range M, kappa j * c j ^ 2 := by
    rw [hs_def M, hs_def N]; simp only [Submodule.coe_sum, Submodule.coe_smul]
    rw [energyFormH1_sum_left (Finset.range M) hcoeff]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [TauCeti.PDE.energyFormH1_smul_left, energyFormH1_sum_right (Finset.range N) hcoeff,
      Finset.sum_eq_single j]
    · rw [TauCeti.PDE.energyFormH1_smul_right, hu_diag j]; ring
    · intro i _ hij; rw [TauCeti.PDE.energyFormH1_smul_right, hu_orth (Ne.symm hij), mul_zero]
    · intro hj_not
      exact False.elim (hj_not (Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hj) hMN)))
  rw [Metric.cauchySeq_iff]; intro eps heps
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.1 hsum_bdd.hasSum.tendsto_sum_nat.cauchySeq
    (c₀ * eps ^ 2) (mul_pos hc₀_pos (sq_pos_of_pos heps))
  refine ⟨N₀, fun M hM N hN ↦ ?_⟩
  wlog hMN : M ≤ N generalizing M N
  · rw [dist_comm]; exact this N hN M hM (le_of_not_ge hMN)
  have hg_diff : gSeq N - gSeq M =
      TauCeti.W1p.gradient ((s N - s M : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2) := by
    dsimp [gSeq]; rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply,
      ← TauCeti.W1p.gradientL_apply, ← map_sub]
  let S_N := ∑ j ∈ Finset.range N, kappa j * c j ^ 2
  let S_M := ∑ j ∈ Finset.range M, kappa j * c j ^ 2
  have he_N : TauCeti.PDE.energyFormH1 a 0 0
      (s N : TauCeti.W1p mu Ω 2) (s N : TauCeti.W1p mu Ω 2) = S_N :=
    (congrArg (fun z : TauCeti.W1p0 mu Ω 2 ↦
      TauCeti.PDE.energyFormH1 a 0 0 (z : TauCeti.W1p mu Ω 2) (z : TauCeti.W1p mu Ω 2))
      (hs_def N)).trans (energyFormH1_sum_u_aux hcoeff kappa u hu_diag hu_orth (Finset.range N) c)
  have he_M : TauCeti.PDE.energyFormH1 a 0 0
      (s M : TauCeti.W1p mu Ω 2) (s M : TauCeti.W1p mu Ω 2) = S_M :=
    (congrArg (fun z : TauCeti.W1p0 mu Ω 2 ↦
      TauCeti.PDE.energyFormH1 a 0 0 (z : TauCeti.W1p mu Ω 2) (z : TauCeti.W1p mu Ω 2))
      (hs_def M)).trans (energyFormH1_sum_u_aux hcoeff kappa u hu_diag hu_orth (Finset.range M) c)
  have hcalc : (S_N - ∑ j ∈ Finset.range M, kappa j * c j ^ 2) -
      (∑ j ∈ Finset.range M, kappa j * c j ^ 2 - S_M) = S_N - S_M := by dsimp [S_N, S_M]; ring
  have hdiff_E : TauCeti.PDE.energyFormH1 a 0 0
      ((s N - s M : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2)
      ((s N - s M : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2) = S_N - S_M :=
    (energyFormH1_sub_self hcoeff (s N : TauCeti.W1p mu Ω 2) (s M : TauCeti.W1p mu Ω 2)).trans
      ((congrArg₂ (· - ·)
        (congrArg₂ (· - ·) he_N ((hsymm (s N) (s M)).trans (h_s_inner hMN)))
        (congrArg₂ (· - ·) (h_s_inner hMN) he_M)).trans hcalc)
  have hcoer_diff : c₀ * ‖gSeq N - gSeq M‖ ^ 2 ≤ S_N - S_M := by
    have h0 : c₀ * ‖gSeq N - gSeq M‖ ^ 2 = c₀ *
        ‖TauCeti.W1p.gradient ((s N - s M : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2)‖ ^ 2 := by
      rw [hg_diff]
    exact h0.trans_le ((hc₀ (s N - s M)).trans_eq hdiff_E)
  have hdist_sum : dist S_N S_M < c₀ * eps ^ 2 := hN₀ N hN M hM
  rw [Real.dist_eq, abs_of_nonneg ((mul_nonneg hc₀_pos.le (sq_nonneg _)).trans hcoer_diff)]
    at hdist_sum
  have hsq_lt : ‖gSeq N - gSeq M‖ ^ 2 < eps ^ 2 := by nlinarith
  rw [dist_eq_norm, norm_sub_rev]
  have h_abs : |‖gSeq N - gSeq M‖| < |eps| := sq_lt_sq.1 hsq_lt
  rw [abs_of_nonneg (norm_nonneg _), abs_of_pos heps] at h_abs; exact h_abs

private lemma cauchySeq_w1p0_of_value_gradient (s : ℕ → TauCeti.W1p0 mu Ω 2)
    (hf : CauchySeq fun N ↦ TauCeti.W1p.value (s N : TauCeti.W1p mu Ω 2))
    (hg : CauchySeq fun N ↦ TauCeti.W1p.gradient (s N : TauCeti.W1p mu Ω 2)) : CauchySeq s := by
  rw [Metric.cauchySeq_iff]; intro eps heps
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 hf (eps / 2) (half_pos heps)
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.1 hg (eps / 2) (half_pos heps)
  refine ⟨max N₁ N₂, fun M hM N hN ↦ ?_⟩
  have hle := TauCeti.W1p.norm_le_norm_value_add_norm_gradient
    (((s M - s N : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2))
  have hval_sub : TauCeti.W1p.value ((s M - s N : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2) =
      TauCeti.W1p.value (s M : TauCeti.W1p mu Ω 2) - TauCeti.W1p.value (s N : TauCeti.W1p mu Ω 2) :=
    (TauCeti.W1p.valueL_apply _).symm.trans
      ((TauCeti.W1p.valueL.map_sub (s M : TauCeti.W1p mu Ω 2) (s N : TauCeti.W1p mu Ω 2)).trans
        (congrArg₂ (· - ·) (TauCeti.W1p.valueL_apply _) (TauCeti.W1p.valueL_apply _)))
  have hgrad_sub : TauCeti.W1p.gradient ((s M - s N : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2) =
      TauCeti.W1p.gradient (s M : TauCeti.W1p mu Ω 2) -
        TauCeti.W1p.gradient (s N : TauCeti.W1p mu Ω 2) :=
    (TauCeti.W1p.gradientL_apply _).symm.trans
      ((TauCeti.W1p.gradientL.map_sub (s M : TauCeti.W1p mu Ω 2) (s N : TauCeti.W1p mu Ω 2)).trans
        (congrArg₂ (· - ·) (TauCeti.W1p.gradientL_apply _) (TauCeti.W1p.gradientL_apply _)))
  have hle' : ‖((s M - s N : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2)‖ ≤
      ‖TauCeti.W1p.value (s M : TauCeti.W1p mu Ω 2) -
        TauCeti.W1p.value (s N : TauCeti.W1p mu Ω 2)‖ +
      ‖TauCeti.W1p.gradient (s M : TauCeti.W1p mu Ω 2) -
        TauCeti.W1p.gradient (s N : TauCeti.W1p mu Ω 2)‖ :=
    hle.trans_eq (congrArg₂ (· + ·) (congrArg norm hval_sub) (congrArg norm hgrad_sub))
  rw [dist_eq_norm]
  have hd1 : ‖TauCeti.W1p.value (s M : TauCeti.W1p mu Ω 2) -
      TauCeti.W1p.value (s N : TauCeti.W1p mu Ω 2)‖ < eps / 2 := by
    simpa [dist_eq_norm] using hN₁ M (le_of_max_le_left hM) N (le_of_max_le_left hN)
  have hd2 : ‖TauCeti.W1p.gradient (s M : TauCeti.W1p mu Ω 2) -
      TauCeti.W1p.gradient (s N : TauCeti.W1p mu Ω 2)‖ < eps / 2 := by
    simpa [dist_eq_norm] using hN₂ M (le_of_max_le_right hM) N (le_of_max_le_right hN)
  exact hle'.trans_lt (add_lt_add hd1 hd2 |>.trans_eq (add_halves eps))

private lemma tendsto_gradient_partial_sum
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (mu.restrict Ω))
    (hsymm : ∀ u v : TauCeti.W1p0 mu Ω 2,
      TauCeti.PDE.energyFormH1 a 0 0 (u : TauCeti.W1p mu Ω 2) (v : TauCeti.W1p mu Ω 2) =
      TauCeti.PDE.energyFormH1 a 0 0 (v : TauCeti.W1p mu Ω 2) (u : TauCeti.W1p mu Ω 2))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))))
    (kappa : ℕ → ℝ) (u : ℕ → TauCeti.W1p0 mu Ω 2)
    (hpos : ∀ k, 0 < kappa k) (hval : ∀ k, TauCeti.W1p.value (u k : TauCeti.W1p mu Ω 2) = basis k)
    (hu_diag : ∀ k, TauCeti.PDE.energyFormH1 a 0 0
      (u k : TauCeti.W1p mu Ω 2) (u k : TauCeti.W1p mu Ω 2) = kappa k)
    (hu_orth : ∀ {j k}, j ≠ k → TauCeti.PDE.energyFormH1 a 0 0
      (u j : TauCeti.W1p mu Ω 2) (u k : TauCeti.W1p mu Ω 2) = 0)
    (hbessel : ∀ (v : TauCeti.W1p0 mu Ω 2) (N : ℕ),
      (∑ j ∈ Finset.range N,
        kappa j * ⟪basis j, TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2)⟫_ℝ ^ 2) ≤
        TauCeti.PDE.energyFormH1 a 0 0 (v : TauCeti.W1p mu Ω 2) (v : TauCeti.W1p mu Ω 2))
    {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hc₀ : ∀ v : TauCeti.W1p0 mu Ω 2, c₀ * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Ω 2)‖ ^ 2 ≤
      TauCeti.PDE.energyFormH1 a 0 0 (v : TauCeti.W1p mu Ω 2) (v : TauCeti.W1p mu Ω 2))
    (w : TauCeti.W1p0 mu Ω 2) :
    Tendsto (fun N : ℕ ↦ TauCeti.W1p.gradient
        ((∑ j ∈ Finset.range N,
          ⟪basis j, TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2)⟫_ℝ • u j :
            TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2))
      atTop (nhds (TauCeti.W1p.gradient (w : TauCeti.W1p mu Ω 2))) := by
  let c : ℕ → ℝ := fun j ↦ ⟪basis j, TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2)⟫_ℝ
  have hsum_bdd : Summable fun j : ℕ ↦ kappa j * c j ^ 2 :=
    summable_of_sum_range_le (fun j ↦ mul_nonneg (hpos j).le (sq_nonneg _)) (hbessel w)
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ → TauCeti.W1p0 mu Ω 2,
      ∀ N, s N = ∑ j ∈ Finset.range N, c j • u j := ⟨_, fun _ ↦ rfl⟩
  let gSeq : ℕ → Lp (EuclideanSpace ℝ (Fin (n + 1))) 2 (mu.restrict Ω) :=
    fun N ↦ TauCeti.W1p.gradient (s N : TauCeti.W1p mu Ω 2)
  have hg_cauchy : CauchySeq gSeq := cauchySeq_gradient_partial_sum hcoeff hsymm kappa u c
    hsum_bdd hu_diag hu_orth hc₀_pos hc₀ s hs_def
  let fSeq : ℕ → Lp ℝ 2 (mu.restrict Ω) := fun N ↦ TauCeti.W1p.value (s N : TauCeti.W1p mu Ω 2)
  have hf_tendsto : Tendsto fSeq atTop (nhds (TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2))) := by
    refine (basis.hasSum_repr (TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2))).tendsto_sum_nat.congr
      fun N ↦ ?_
    dsimp [fSeq, c]; rw [hs_def N, Submodule.coe_sum]
    conv_rhs => rw [← TauCeti.W1p.valueL_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Submodule.coe_smul, map_smul, TauCeti.W1p.valueL_apply, hval,
      HilbertBasis.repr_apply_apply]
  obtain ⟨wLim, hwLim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_w1p0_of_value_gradient s hf_tendsto.cauchySeq hg_cauchy)
  have hwLim_W1p : Tendsto (fun N ↦ (s N : TauCeti.W1p mu Ω 2)) atTop
      (nhds (wLim : TauCeti.W1p mu Ω 2)) :=
    ((TauCeti.W1p0 mu Ω 2).subtypeL.continuous.tendsto wLim).comp hwLim
  obtain ⟨hfLim, hgLim⟩ := TauCeti.W1p.tendsto_iff_value_gradient.1 hwLim_W1p
  have hw_eq : (wLim : TauCeti.W1p mu Ω 2) = (w : TauCeti.W1p mu Ω 2) :=
    TauCeti.W1p.ext_value (tendsto_nhds_unique hfLim hf_tendsto)
  simpa only [gSeq, hs_def, hw_eq] using hgLim

private lemma tendsto_energyFormH1_sub_partial_sum
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (mu.restrict Ω))
    (kappa : ℕ → ℝ) (u : ℕ → TauCeti.W1p0 mu Ω 2) (c : ℕ → ℝ)
    (hu_diag : ∀ k, TauCeti.PDE.energyFormH1 a 0 0
      (u k : TauCeti.W1p mu Ω 2) (u k : TauCeti.W1p mu Ω 2) = kappa k)
    (hu_orth : ∀ {j k}, j ≠ k → TauCeti.PDE.energyFormH1 a 0 0
      (u j : TauCeti.W1p mu Ω 2) (u k : TauCeti.W1p mu Ω 2) = 0)
    {C₀ : ℝ} (hC₀ : ∀ u v : TauCeti.W1p0 mu Ω 2,
      |TauCeti.PDE.energyFormH1 a 0 0 (u : TauCeti.W1p mu Ω 2) (v : TauCeti.W1p mu Ω 2)| ≤
        C₀ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2)‖ *
          ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Ω 2)‖)
    (w : TauCeti.W1p0 mu Ω 2) (s : ℕ → TauCeti.W1p0 mu Ω 2)
    (hs_def : ∀ N, s N = ∑ j ∈ Finset.range N, c j • u j)
    (hgLim : Tendsto (fun N : ℕ ↦ TauCeti.W1p.gradient (s N : TauCeti.W1p mu Ω 2)) atTop
      (nhds (TauCeti.W1p.gradient (w : TauCeti.W1p mu Ω 2)))) :
    Tendsto (fun N : ℕ ↦
      TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p mu Ω 2) (w : TauCeti.W1p mu Ω 2) -
        ∑ j ∈ Finset.range N, kappa j * c j ^ 2) atTop (nhds 0) := by
  let gSeq : ℕ → Lp (EuclideanSpace ℝ (Fin (n + 1))) 2 (mu.restrict Ω) :=
    fun N ↦ TauCeti.W1p.gradient (s N : TauCeti.W1p mu Ω 2)
  let gw := TauCeti.W1p.gradient (w : TauCeti.W1p mu Ω 2)
  let E := TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p mu Ω 2) (w : TauCeti.W1p mu Ω 2)
  rw [Metric.tendsto_atTop]; intro eps heps
  let B := max C₀ 0
  have hB_nonneg : 0 ≤ B := le_max_right _ _
  have hC₀_le : C₀ ≤ B := le_max_left _ _
  let delta := min 1 (eps / ((B + 1) * (2 * ‖gw‖ + 1)))
  have hdelta_pos : 0 < delta := lt_min zero_lt_one
    (div_pos heps (mul_pos (by linarith) (by linarith [norm_nonneg gw])))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hgLim delta hdelta_pos
  refine ⟨N₁, fun N hN ↦ ?_⟩
  have hdN : ‖gSeq N - gw‖ < delta := by simpa [dist_eq_norm] using hN₁ N hN
  have hgN_bound : ‖gSeq N‖ ≤ ‖gw‖ + 1 := by
    have hd1 : ‖gSeq N - gw‖ ≤ 1 := hdN.le.trans (min_le_left _ _)
    calc ‖gSeq N‖ = ‖(gSeq N - gw) + gw‖ := by rw [sub_add_cancel]
      _ ≤ ‖gSeq N - gw‖ + ‖gw‖ := norm_add_le _ _
      _ ≤ ‖gw‖ + 1 := by linarith
  let diffW : TauCeti.W1p0 mu Ω 2 := w - s N
  have henergy_N : TauCeti.PDE.energyFormH1 a 0 0
      (s N : TauCeti.W1p mu Ω 2) (s N : TauCeti.W1p mu Ω 2) =
      ∑ j ∈ Finset.range N, kappa j * c j ^ 2 := (congrArg (fun z : TauCeti.W1p0 mu Ω 2 ↦
      TauCeti.PDE.energyFormH1 a 0 0 (z : TauCeti.W1p mu Ω 2) (z : TauCeti.W1p mu Ω 2))
      (hs_def N)).trans (energyFormH1_sum_u_aux hcoeff kappa u hu_diag hu_orth (Finset.range N) c)
  have halg : E - ∑ j ∈ Finset.range N, kappa j * c j ^ 2 =
      TauCeti.PDE.energyFormH1 a 0 0 (diffW : TauCeti.W1p mu Ω 2) (w : TauCeti.W1p mu Ω 2) +
      TauCeti.PDE.energyFormH1 a 0 0 (s N : TauCeti.W1p mu Ω 2) (diffW : TauCeti.W1p mu Ω 2) := by
    dsimp [E]
    rw [show (diffW : TauCeti.W1p mu Ω 2) = (w : TauCeti.W1p mu Ω 2) - (s N : TauCeti.W1p mu Ω 2)
      from rfl, TauCeti.PDE.energyFormH1_sub_left (b := 0) (c := 0) hcoeff,
      energyFormH1_sub_right hcoeff, henergy_N]; ring
  rw [Real.dist_eq, sub_zero, halg]
  have hg_sub : TauCeti.W1p.gradient (diffW : TauCeti.W1p mu Ω 2) = gw - gSeq N :=
    (TauCeti.W1p.gradientL_apply ((w : TauCeti.W1p mu Ω 2) - (s N : TauCeti.W1p mu Ω 2))).symm.trans
      ((TauCeti.W1p.gradientL.map_sub (w : TauCeti.W1p mu Ω 2) (s N : TauCeti.W1p mu Ω 2)).trans
        (congrArg₂ (· - ·) (TauCeti.W1p.gradientL_apply (w : TauCeti.W1p mu Ω 2))
          (TauCeti.W1p.gradientL_apply (s N : TauCeti.W1p mu Ω 2))))
  have hb1 : |TauCeti.PDE.energyFormH1 a 0 0
        (diffW : TauCeti.W1p mu Ω 2) (w : TauCeti.W1p mu Ω 2)| ≤ B * ‖gSeq N - gw‖ * ‖gw‖ := by
    have h1 : C₀ * ‖TauCeti.W1p.gradient (diffW : TauCeti.W1p mu Ω 2)‖ *
        ‖TauCeti.W1p.gradient (w : TauCeti.W1p mu Ω 2)‖ = C₀ * ‖gSeq N - gw‖ * ‖gw‖ := by
      rw [hg_sub, norm_sub_rev]
    exact (hC₀ diffW w).trans (h1.trans_le (by gcongr))
  have hb2 : |TauCeti.PDE.energyFormH1 a 0 0
        (s N : TauCeti.W1p mu Ω 2) (diffW : TauCeti.W1p mu Ω 2)| ≤
      B * ‖gSeq N‖ * ‖gSeq N - gw‖ := by
    have h1 : C₀ * ‖TauCeti.W1p.gradient (s N : TauCeti.W1p mu Ω 2)‖ *
        ‖TauCeti.W1p.gradient (diffW : TauCeti.W1p mu Ω 2)‖ = C₀ * ‖gSeq N‖ * ‖gSeq N - gw‖ := by
      rw [hg_sub, norm_sub_rev]
    exact (hC₀ (s N) diffW).trans (h1.trans_le (by gcongr))
  have hstep : B * ‖gSeq N - gw‖ * ‖gw‖ + B * ‖gSeq N‖ * ‖gSeq N - gw‖ ≤
      (B + 1) * (2 * ‖gw‖ + 1) * ‖gSeq N - gw‖ := by
    have h1 : B * ‖gSeq N‖ ≤ (B + 1) * (‖gw‖ + 1) := by
      nlinarith [hB_nonneg, hgN_bound, norm_nonneg (gSeq N)]
    have h2 : B * ‖gw‖ ≤ (B + 1) * ‖gw‖ := by nlinarith [norm_nonneg gw]
    calc B * ‖gSeq N - gw‖ * ‖gw‖ + B * ‖gSeq N‖ * ‖gSeq N - gw‖
        = (B * ‖gw‖ + B * ‖gSeq N‖) * ‖gSeq N - gw‖ := by ring
      _ ≤ ((B + 1) * ‖gw‖ + (B + 1) * (‖gw‖ + 1)) * ‖gSeq N - gw‖ := by gcongr
      _ = (B + 1) * (2 * ‖gw‖ + 1) * ‖gSeq N - gw‖ := by ring
  have hd2 : ‖gSeq N - gw‖ < eps / ((B + 1) * (2 * ‖gw‖ + 1)) := hdN.trans_le (min_le_right _ _)
  exact ((abs_add_le _ _).trans (add_le_add hb1 hb2)).trans_lt (hstep.trans_lt
    ((lt_div_iff₀' (mul_pos (by linarith) (by linarith [norm_nonneg gw]))).1 hd2))

private lemma hasSum_kappa_inner_sq_energy_aux
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (mu.restrict Ω))
    (hsymm : ∀ u v : TauCeti.W1p0 mu Ω 2,
      TauCeti.PDE.energyFormH1 a 0 0 (u : TauCeti.W1p mu Ω 2) (v : TauCeti.W1p mu Ω 2) =
      TauCeti.PDE.energyFormH1 a 0 0 (v : TauCeti.W1p mu Ω 2) (u : TauCeti.W1p mu Ω 2))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))))
    (kappa : ℕ → ℝ) (u : ℕ → TauCeti.W1p0 mu Ω 2)
    (hpos : ∀ k, 0 < kappa k) (hval : ∀ k, TauCeti.W1p.value (u k : TauCeti.W1p mu Ω 2) = basis k)
    (hu_diag : ∀ k, TauCeti.PDE.energyFormH1 a 0 0
      (u k : TauCeti.W1p mu Ω 2) (u k : TauCeti.W1p mu Ω 2) = kappa k)
    (hu_orth : ∀ {j k}, j ≠ k → TauCeti.PDE.energyFormH1 a 0 0
      (u j : TauCeti.W1p mu Ω 2) (u k : TauCeti.W1p mu Ω 2) = 0)
    (hbessel : ∀ (v : TauCeti.W1p0 mu Ω 2) (N : ℕ),
      (∑ j ∈ Finset.range N,
        kappa j * ⟪basis j, TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2)⟫_ℝ ^ 2) ≤
        TauCeti.PDE.energyFormH1 a 0 0 (v : TauCeti.W1p mu Ω 2) (v : TauCeti.W1p mu Ω 2))
    {c₀ C₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hc₀ : ∀ v : TauCeti.W1p0 mu Ω 2, c₀ * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Ω 2)‖ ^ 2 ≤
      TauCeti.PDE.energyFormH1 a 0 0 (v : TauCeti.W1p mu Ω 2) (v : TauCeti.W1p mu Ω 2))
    (hC₀ : ∀ u v : TauCeti.W1p0 mu Ω 2,
      |TauCeti.PDE.energyFormH1 a 0 0 (u : TauCeti.W1p mu Ω 2) (v : TauCeti.W1p mu Ω 2)| ≤
        C₀ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2)‖ *
          ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Ω 2)‖)
    (w : TauCeti.W1p0 mu Ω 2) :
    HasSum (fun k : ℕ ↦ kappa k * ⟪basis k, TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2)⟫_ℝ ^ 2)
      (TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p mu Ω 2) (w : TauCeti.W1p mu Ω 2)) := by
  let c : ℕ → ℝ := fun j ↦ ⟪basis j, TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2)⟫_ℝ
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ → TauCeti.W1p0 mu Ω 2,
      ∀ N, s N = ∑ j ∈ Finset.range N, c j • u j := ⟨_, fun _ ↦ rfl⟩
  let E := TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p mu Ω 2) (w : TauCeti.W1p mu Ω 2)
  have hgLim' : Tendsto (fun N : ℕ ↦ TauCeti.W1p.gradient (s N : TauCeti.W1p mu Ω 2)) atTop
      (nhds (TauCeti.W1p.gradient (w : TauCeti.W1p mu Ω 2))) := by
    simpa only [hs_def] using tendsto_gradient_partial_sum hcoeff hsymm basis kappa u hpos hval
      hu_diag hu_orth hbessel hc₀_pos hc₀ w
  have hdiff_lim := tendsto_energyFormH1_sub_partial_sum hcoeff kappa u c hu_diag hu_orth hC₀
    w s hs_def hgLim'
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ mul_nonneg (hpos j).le (sq_nonneg _))]
  have h0 : nhds (E - 0) = nhds E := by rw [sub_zero]
  exact h0 ▸ ((tendsto_const_nhds.sub hdiff_lim).congr'
    (Eventually.of_forall fun N ↦ by dsimp [E]; ring))

end ParsevalEnergy

/-- **Energy-space Parseval + discrete Jensen lower bound**: for any `L²`-normalized complex
function `fℂ` whose real and imaginary parts are values of `w_re, w_im : W^{1,2}_0(Ω)`, we have
`max (lam - (a(w_re, w_re) + a(w_im, w_im))) 0 ≤
  ∑' k, max (lam - d.kappa k) 0 * ‖⟪d.basisℂ k, fℂ⟫_ℂ‖²`. -/
theorem le_tsum_riesz_inner_sq_of_mem_w1p0 (d : DirichletEigenData Ω a)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ω))
    (hsymm : ∀ u v : TauCeti.W1p0 volume Ω 2,
      TauCeti.PDE.energyFormH1 a 0 0 (u : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) =
      TauCeti.PDE.energyFormH1 a 0 0 (v : TauCeti.W1p volume Ω 2) (u : TauCeti.W1p volume Ω 2))
    {c₀ C₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hc₀ : ∀ v : TauCeti.W1p0 volume Ω 2,
      c₀ * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
        TauCeti.PDE.energyFormH1 a 0 0 (v : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2))
    (hC₀ : ∀ u v : TauCeti.W1p0 volume Ω 2,
      |TauCeti.PDE.energyFormH1 a 0 0 (u : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2)| ≤
        C₀ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ *
          ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖)
    {w_re w_im : TauCeti.W1p0 volume Ω 2}
    {fℂ : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hf_re : lpRe (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) fℂ =
      TauCeti.W1p.value (w_re : TauCeti.W1p volume Ω 2))
    (hf_im : lpIm (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) fℂ =
      TauCeti.W1p.value (w_im : TauCeti.W1p volume Ω 2))
    (hf_norm : ‖fℂ‖ = 1) (lam : ℝ) :
    max (lam - (TauCeti.PDE.energyFormH1 a 0 0 (w_re : TauCeti.W1p volume Ω 2)
        (w_re : TauCeti.W1p volume Ω 2) +
      TauCeti.PDE.energyFormH1 a 0 0 (w_im : TauCeti.W1p volume Ω 2)
        (w_im : TauCeti.W1p volume Ω 2))) 0 ≤
      ∑' k : ℕ, max (lam - d.kappa k) 0 * ‖⟪d.basisℂ k, fℂ⟫_ℂ‖ ^ 2 := by
  have hnonneg : ∀ v : TauCeti.W1p0 volume Ω 2,
      0 ≤ TauCeti.PDE.energyFormH1 a 0 0 (v : TauCeti.W1p volume Ω 2)
        (v : TauCeti.W1p volume Ω 2) := fun v ↦ (mul_nonneg hc₀_pos.le (sq_nonneg _)).trans (hc₀ v)
  have hparseval_energy := hasSum_kappa_inner_sq_energy_aux hcoeff hsymm d.basis d.kappa d.u
    d.kappa_pos d.value_u d.energyFormH1_u_u d.energyFormH1_u_ne
    (d.sum_kappa_inner_sq_le hcoeff hsymm hnonneg) hc₀_pos hc₀ hC₀
  let E := TauCeti.PDE.energyFormH1 a 0 0 (w_re : TauCeti.W1p volume Ω 2)
      (w_re : TauCeti.W1p volume Ω 2) +
    TauCeti.PDE.energyFormH1 a 0 0 (w_im : TauCeti.W1p volume Ω 2)
      (w_im : TauCeti.W1p volume Ω 2)
  have hsum_E : HasSum (fun k : ℕ ↦ d.kappa k * ‖⟪d.basisℂ k, fℂ⟫_ℂ‖ ^ 2) E := by
    refine ((hparseval_energy w_re).add (hparseval_energy w_im)).congr_fun fun k ↦ ?_
    rw [d.basisℂ_apply, norm_sq_inner_lpOfReal_left, hf_re, hf_im]; ring
  have hparsevalℂ : HasSum (fun k : ℕ ↦ ‖⟪d.basisℂ k, fℂ⟫_ℂ‖ ^ 2) 1 := by
    have hlp :
        HasSum (fun k : ℕ ↦ ‖(d.basisℂ.repr fℂ : ℕ → ℂ) k‖ ^ 2) (‖d.basisℂ.repr fℂ‖ ^ 2) := by
      simpa using lp.hasSum_norm (p := 2) (by norm_num) (d.basisℂ.repr fℂ)
    rw [d.basisℂ.repr.norm_map fℂ, hf_norm, one_pow] at hlp
    exact hlp.congr_fun fun k ↦ by rw [d.basisℂ.repr_apply_apply]
  have hsum_diff :
      HasSum (fun k : ℕ ↦ (lam - d.kappa k) * ‖⟪d.basisℂ k, fℂ⟫_ℂ‖ ^ 2) (lam - E) := by
    simpa [sub_mul, mul_one] using (hparsevalℂ.mul_left lam).sub hsum_E
  have hsummable_rhs : Summable fun k : ℕ ↦ max (lam - d.kappa k) 0 * ‖⟪d.basisℂ k, fℂ⟫_ℂ‖ ^ 2 := by
    classical
    refine summable_of_ne_finset_zero
      (s := (finite_setOf_lt_of_tendsto d.kappa_tendsto lam).toFinset) fun k hk ↦ ?_
    rw [Finite.mem_toFinset, mem_ofPred_eq, not_lt] at hk; simp [max_eq_right (sub_nonpos.2 hk)]
  refine max_le ?_ (tsum_nonneg fun _ ↦ mul_nonneg (le_max_right _ _) (sq_nonneg _))
  rw [← hsum_diff.tsum_eq]
  exact hsum_diff.summable.tsum_le_tsum
    (fun _ ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hsummable_rhs

end BerezinAndJensen

end Papers.arxiv_2406_16657

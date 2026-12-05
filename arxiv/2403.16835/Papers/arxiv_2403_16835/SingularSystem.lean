module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Clemens Kirisits, Noemi Naujoks, and Otmar
Scherzer, "Diffraction Tomography for a Generalized Incident Field", arXiv:2403.16835 (v1),
https://arxiv.org/abs/2403.16835. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2403_16835/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.InnerProductSpace.Schmidt

/-!
# Singular Systems and Best-Approximate Hilbert-Space Inversion

Formalizes the abstract operator-theoretic part of Section 3.1 of Kirisits,
Naujoks, and Scherzer, *Diffraction Tomography for a Generalized Incident Field*
(`arXiv:2403.16835v1`): least-squares and best-approximate (minimum-norm least-squares) solutions
of bounded linear equations between complex Hilbert spaces, singular systems of compact operators,
decreasing singular-value enumeration, singular-value operator expansion, the Picard solvability
criterion, unconditional series representation of the best-approximate solution, and agreement with
the closed-range Moore–Penrose pseudoinverse.

## Main declarations

* `Papers.arxiv_2403_16835.IsLeastSquaresSolution`,
  `Papers.arxiv_2403_16835.IsBestApproxSolution`: least-squares and minimum-norm least-squares
  solutions of `K g = m`, together with normal-equation and `(ker K)ᗮ` characterizations.
* `Papers.arxiv_2403_16835.IsSingularSystem`: singular systems `(σ, v, u)` of compact operators
  `K : X →L[ℂ] Y`, left-singular vector orthonormality, shifted adjoint relations, cofinite decay,
  decreasing enumeration `IsSingularSystem.exists_antitone_equiv`, `(ker K)ᗮ` Hilbert basis
  `IsSingularSystem.kerOrthogonalBasis`, and singular-value expansion
  `IsSingularSystem.hasSum_apply`.
* `Papers.arxiv_2403_16835.IsSingularSystem.exists_isLeastSquaresSolution_iff`,
  `Papers.arxiv_2403_16835.IsSingularSystem.hasSum_bestApprox`,
  `Papers.arxiv_2403_16835.IsSingularSystem.isBestApproxSolution_tsum`,
  `Papers.arxiv_2403_16835.IsSingularSystem.existsUnique_isBestApproxSolution`,
  `Papers.arxiv_2403_16835.IsSingularSystem.tsum_eq_moorePenrose`: Picard solvability criterion,
  series representation and uniqueness of the best-approximate solution, and closed-range
  Moore–Penrose bridge.

## Source correspondence

* `arXiv:2403.16835v1`, Section 3.1:
  * `\label{def:sing_sys}` (`inversion.tex:33-36`): `IsSingularSystem`,
    `IsSingularSystem.norm_apply_right`, `IsSingularSystem.apply_right`,
    `IsSingularSystem.orthonormal_left`, `IsSingularSystem.adjoint_apply_left`,
    `IsSingularSystem.finite_setOf_le_sigma`, `IsSingularSystem.tendsto_sigma_cofinite`,
    `IsSingularSystem.exists_antitone_equiv`, `IsSingularSystem.kerOrthogonalBasis`,
    `IsSingularSystem.hasSum_apply`.
  * Best-approximate solution and Picard criterion (`inversion.tex:93-105`, citing
    Engl–Hanke–Neubauer §2.2): `IsLeastSquaresSolution`, `IsBestApproxSolution`,
    `isLeastSquaresSolution_iff_adjoint_sub_eq_zero`,
    `isBestApproxSolution_iff_mem_ker_orthogonal`,
    `IsSingularSystem.exists_isLeastSquaresSolution_iff`, `IsSingularSystem.hasSum_bestApprox`,
    `IsSingularSystem.isBestApproxSolution_tsum`,
    `IsSingularSystem.existsUnique_isBestApproxSolution`,
    `IsSingularSystem.tsum_eq_moorePenrose`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2403_16835

/-! ### Least-squares and best-approximate solution predicates -/

section SingularSystemDefs

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- `g : X` is a **least-squares solution** of `K g = m` if `‖K g - m‖ ≤ ‖K h - m‖` for all `h`. -/
@[expose]
def IsLeastSquaresSolution (K : X →L[ℂ] Y) (m : Y) (g : X) : Prop :=
  ∀ h : X, ‖K g - m‖ ≤ ‖K h - m‖

theorem isLeastSquaresSolution_def (K : X →L[ℂ] Y) (m : Y) (g : X) :
    IsLeastSquaresSolution K m g = ∀ h : X, ‖K g - m‖ ≤ ‖K h - m‖ := rfl

@[simp, grind =]
theorem isLeastSquaresSolution_iff_norm_eq_iInf (K : X →L[ℂ] Y) (m : Y) (g : X) :
    IsLeastSquaresSolution K m g ↔ ‖K g - m‖ = ⨅ h : X, ‖K h - m‖ := by
  have hb : BddBelow (Set.range fun h : X ↦ ‖K h - m‖) := ⟨0, by rintro _ ⟨_, rfl⟩; positivity⟩
  rw [isLeastSquaresSolution_def, eq_comm, le_antisymm_iff, and_iff_right (ciInf_le hb g),
    le_ciInf_iff hb]

/-- `g : X` is a **best-approximate solution** (minimum-norm least-squares solution) of `K g = m`
if `g` is a least-squares solution and `‖g‖ ≤ ‖g'‖` for every least-squares solution `g'`. -/
@[expose]
def IsBestApproxSolution (K : X →L[ℂ] Y) (m : Y) (g : X) : Prop :=
  IsLeastSquaresSolution K m g ∧ ∀ g' : X, IsLeastSquaresSolution K m g' → ‖g‖ ≤ ‖g'‖

theorem isBestApproxSolution_def (K : X →L[ℂ] Y) (m : Y) (g : X) :
    IsBestApproxSolution K m g =
      (IsLeastSquaresSolution K m g ∧ ∀ g' : X, IsLeastSquaresSolution K m g' → ‖g‖ ≤ ‖g'‖) := rfl

@[simp, grind =]
theorem isBestApproxSolution_iff (K : X →L[ℂ] Y) (m : Y) (g : X) :
    IsBestApproxSolution K m g ↔
      IsLeastSquaresSolution K m g ∧ ∀ g' : X, IsLeastSquaresSolution K m g' → ‖g‖ ≤ ‖g'‖ :=
  Iff.rfl

end SingularSystemDefs

section KerOrthogonalProjection

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

private lemma apply_starProjection_ker_orthogonal (K : X →L[ℂ] Y) (x : X) :
    K (K.kerᗮ.starProjection x) = K x := by
  have : CompleteSpace K.ker := (isClosed_singleton.preimage K.continuous).completeSpace_coe
  have : CompleteSpace K.kerᗮ := K.ker.isClosed_orthogonal.completeSpace_coe
  have hmem : K.ker.starProjection x ∈ K.ker := K.ker.starProjection_apply_mem x
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem
  rw [K.ker.starProjection_orthogonal_val, map_sub, hmem, sub_zero]

end KerOrthogonalProjection

/-! ### Decreasing enumeration of positive cofinite-null families -/

section AntitoneEnumeration

private lemma exists_antitone_equiv_of_finite_setOf_le {ι : Type*} [Countable ι] [Infinite ι]
    {σ : ι → ℝ} (hpos : ∀ i : ι, 0 < σ i) (hfin : ∀ {ε : ℝ}, 0 < ε → {i : ι | ε ≤ σ i}.Finite) :
    ∃ e : ℕ ≃ ι, Antitone (σ ∘ e) := by
  classical
  obtain ⟨idx, hidx⟩ := Countable.exists_injective_nat ι
  let prec : ι → ι → Prop := fun j k ↦ σ k < σ j ∨ (σ j = σ k ∧ idx j < idx k)
  have hPfin : ∀ k : ι, {j : ι | prec j k}.Finite := fun k ↦
    (hfin (hpos k)).subset fun j hj ↦ hj.elim le_of_lt fun h ↦ h.1.ge
  let S : ι → Finset ι := fun k ↦ (hPfin k).toFinset
  let r : ι → ℕ := fun k ↦ (S k).card
  have hmem : ∀ j k : ι, j ∈ S k ↔ prec j k := fun j k ↦ (hPfin k).mem_toFinset
  have hirrefl : ∀ k : ι, ¬ prec k k :=
    fun k h ↦ h.elim (lt_irrefl _) fun ⟨_, hlt⟩ ↦ lt_irrefl _ hlt
  have htrans : ∀ {a b c : ι}, prec a b → prec b c → prec a c := by
    rintro a b c (hab | ⟨hab, hiab⟩) (hbc | ⟨hbc, hibc⟩)
    · exact Or.inl (hbc.trans hab)
    · exact Or.inl (hbc ▸ hab)
    · exact Or.inl (hab.symm ▸ hbc)
    · exact Or.inr ⟨hab.trans hbc, hiab.trans hibc⟩
  have htrich : ∀ {j k : ι}, j ≠ k → prec j k ∨ prec k j := fun {j k} hjk ↦ by
    rcases lt_trichotomy (σ j) (σ k) with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · rcases lt_trichotomy (idx j) (idx k) with hij | hije | hji
      · exact Or.inl (Or.inr ⟨heq, hij⟩)
      · exact absurd (hidx hije) hjk
      · exact Or.inr (Or.inr ⟨heq.symm, hji⟩)
    · exact Or.inl (Or.inl hgt)
  have hr_lt : ∀ {j k : ι}, prec j k → r j < r k := fun {j k} hjk ↦
    Finset.card_lt_card (Finset.ssubset_def.mpr
      ⟨fun x hx ↦ (hmem x k).mpr (htrans ((hmem x j).mp hx) hjk),
       fun hsub ↦ hirrefl j ((hmem j j).mp (hsub ((hmem j k).mpr hjk)))⟩)
  have hr_inj : Function.Injective r := fun j k hjk_eq ↦
    by_contra fun hne ↦ (htrich hne).elim (fun h ↦ (hr_lt h).ne hjk_eq)
      (fun h ↦ (hr_lt h).ne' hjk_eq)
  have hr_surj : Function.Surjective r := fun n ↦ by
    have hex : ∃ m : ℕ, n ≤ m ∧ ∃ k : ι, r k = m := by
      let A : Finset ℕ := ((Finset.range (n + 1)).map (Infinite.natEmbedding ι)).image r
      have hcard : A.card = n + 1 := by
        rw [Finset.card_image_of_injective _ hr_inj, Finset.card_map, Finset.card_range]
      by_contra! hall
      have hsub : A ⊆ Finset.range n := fun m hm ↦ by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_range.mpr (lt_of_not_ge fun hnm ↦ hall (r k) hnm k rfl)
      have hle : A.card ≤ (Finset.range n).card := Finset.card_le_card hsub
      rw [hcard, Finset.card_range] at hle
      omega
    obtain ⟨hnm, k, hrk⟩ := Nat.find_spec hex
    have himg : (S k).image r ⊆ Finset.range n := fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hlt_m : r x < Nat.find hex := hrk ▸ hr_lt ((hmem x k).mp hx)
      have hnot := Nat.find_min hex hlt_m
      exact Finset.mem_range.mpr (lt_of_not_ge fun hnx ↦ hnot ⟨hnx, x, rfl⟩)
    have hmn : Nat.find hex ≤ n := by
      calc Nat.find hex = r k := hrk.symm
        _ = ((S k).image r).card := (Finset.card_image_of_injective _ hr_inj).symm
        _ ≤ (Finset.range n).card := Finset.card_le_card himg
        _ = n := Finset.card_range n
    exact ⟨k, by omega⟩
  let e₀ : ι ≃ ℕ := Equiv.ofBijective r ⟨hr_inj, hr_surj⟩
  refine ⟨e₀.symm, fun a b hab ↦ by_contra fun hnot ↦ ?_⟩
  have hlt : e₀ (e₀.symm b) < e₀ (e₀.symm a) := hr_lt (Or.inl (lt_of_not_ge hnot))
  rw [e₀.apply_symm_apply, e₀.apply_symm_apply] at hlt
  omega

end AntitoneEnumeration

/-! ### Singular systems of compact Hilbert-space operators -/

section SingularSystem

variable {X Y ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- A singular system `(σ, v, u)` of a compact linear operator `K : X →L[ℂ] Y` between complex
Hilbert spaces: `σ i > 0`, `v` is an orthonormal family of eigenvectors of `K* K` with eigenvalues
`σ i ^ 2` whose closed linear span contains `(ker K)ᗮ`, and `u i = ‖K (v i)‖⁻¹ • K (v i)`. -/
structure IsSingularSystem (K : X →L[ℂ] Y) (σ : ι → ℝ) (v : ι → X) (u : ι → Y) : Prop where
  /-- The operator `K` is compact. -/
  is_compact : IsCompactOperator K
  /-- Every singular value `σ i` is strictly positive. -/
  sigma_pos : ∀ i : ι, 0 < σ i
  /-- The right singular vectors `v` form an orthonormal family in `X`. -/
  orthonormal_right : Orthonormal ℂ v
  /-- Each `(σ i ^ 2, v i)` is an eigenpair of `K* K`. -/
  adjoint_comp_self_apply : ∀ i : ι, K.adjoint (K (v i)) = ((σ i : ℂ) ^ 2) • v i
  /-- The closed linear span of the right singular vectors contains `(ker K)ᗮ`. -/
  ker_orthogonal_le : K.kerᗮ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure
  /-- Each left singular vector `u i` is the normalized image `‖K (v i)‖⁻¹ • K (v i)`. -/
  left_eq : ∀ i : ι, u i = ((‖K (v i)‖ : ℂ)⁻¹) • K (v i)

section BasicProperties

variable {K : X →L[ℂ] Y} {σ : ι → ℝ} {v : ι → X} {u : ι → Y}

/-- For a singular system `(σ, v, u)` of `K`, `‖K (v i)‖ = σ i`. -/
theorem IsSingularSystem.norm_apply_right (hS : IsSingularSystem K σ v u) (i : ι) :
    ‖K (v i)‖ = σ i := by
  have hsq_c : ((‖K (v i)‖ : ℂ) ^ 2) = ((σ i : ℂ) ^ 2) :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (K (v i))).symm.trans <|
      (K.adjoint_inner_right (v i) (K (v i))).symm.trans <| by
        rw [hS.adjoint_comp_self_apply i, inner_smul_right, inner_self_eq_norm_sq_to_K,
          hS.orthonormal_right.1 i]; simp
  have hsq : ‖K (v i)‖ ^ 2 = σ i ^ 2 := by exact_mod_cast hsq_c
  nlinarith [norm_nonneg (K (v i)), (hS.sigma_pos i).le]

/-- Each right singular vector satisfies `K (v i) = σ i • u i`. -/
theorem IsSingularSystem.apply_right (hS : IsSingularSystem K σ v u) (i : ι) :
    K (v i) = (σ i : ℂ) • u i := by
  rw [hS.left_eq i, hS.norm_apply_right i, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hS.sigma_pos i).ne'), one_smul]

/-- Left singular vectors satisfy `u i = (σ i)⁻¹ • K (v i)`. -/
theorem IsSingularSystem.left_eq_inv_sigma_smul (hS : IsSingularSystem K σ v u) (i : ι) :
    u i = ((σ i : ℂ)⁻¹) • K (v i) := by rw [hS.left_eq i, hS.norm_apply_right i]

/-- The images `K (v i)` of distinct right singular vectors are orthogonal in `Y`. -/
theorem IsSingularSystem.pairwise_inner_apply_right_eq_zero (hS : IsSingularSystem K σ v u) :
    Pairwise fun i j ↦ ⟪K (v i), K (v j)⟫_ℂ = 0 := fun i j hij ↦ by
  change ⟪K (v i), K (v j)⟫_ℂ = 0
  rw [← K.adjoint_inner_right, hS.adjoint_comp_self_apply j, inner_smul_right,
    hS.orthonormal_right.2 hij, mul_zero]

/-- The left singular vectors `u` of a singular system form an orthonormal family in `Y`. -/
theorem IsSingularSystem.orthonormal_left (hS : IsSingularSystem K σ v u) : Orthonormal ℂ u :=
  ⟨fun i ↦ by
    rw [hS.left_eq_inv_sigma_smul i, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (hS.sigma_pos i).le, hS.norm_apply_right i,
      inv_mul_cancel₀ (hS.sigma_pos i).ne'],
   fun {i j} hij ↦ by
    change ⟪u i, u j⟫_ℂ = 0
    rw [hS.left_eq_inv_sigma_smul i, hS.left_eq_inv_sigma_smul j, inner_smul_left,
      inner_smul_right, hS.pairwise_inner_apply_right_eq_zero hij, mul_zero, mul_zero]⟩

/-- Each left singular vector satisfies `K.adjoint (u i) = σ i • v i`. -/
theorem IsSingularSystem.adjoint_apply_left (hS : IsSingularSystem K σ v u) (i : ι) :
    K.adjoint (u i) = (σ i : ℂ) • v i := by
  rw [hS.left_eq_inv_sigma_smul i, map_smul, hS.adjoint_comp_self_apply i, smul_smul, sq,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hS.sigma_pos i).ne')]

/-- Only finitely many singular values of a compact operator exceed any `ε > 0`. -/
theorem IsSingularSystem.finite_setOf_le_sigma (hS : IsSingularSystem K σ v u) {ε : ℝ}
    (hε : 0 < ε) : {i : ι | ε ≤ σ i}.Finite := by
  simpa only [hS.norm_apply_right] using
    hS.orthonormal_right.finite_setOf_le_norm_apply hS.is_compact hε

/-- Singular values tend to `0` along `cofinite`, justifying decreasing enumeration. -/
theorem IsSingularSystem.tendsto_sigma_cofinite (hS : IsSingularSystem K σ v u) :
    Tendsto σ cofinite (𝓝 0) := by
  simpa only [hS.norm_apply_right] using
    hS.orthonormal_right.tendsto_norm_apply_cofinite hS.is_compact

/-- For a countably infinite singular system `(σ, v, u)` of `K`, there exists a bijection
`e : ℕ ≃ ι` enumerating the singular values in decreasing (`Antitone`) order
`σ (e 0) ≥ σ (e 1) ≥ ⋯ > 0`. -/
theorem IsSingularSystem.exists_antitone_equiv [Countable ι] [Infinite ι]
    (hS : IsSingularSystem K σ v u) :
    ∃ e : ℕ ≃ ι, Antitone (σ ∘ e) :=
  exists_antitone_equiv_of_finite_setOf_le hS.sigma_pos hS.finite_setOf_le_sigma

/-- Every right singular vector `v i` lies in `(ker K)ᗮ`. -/
theorem IsSingularSystem.right_mem_ker_orthogonal (hS : IsSingularSystem K σ v u) (i : ι) :
    v i ∈ K.kerᗮ := by
  rw [show v i = ((σ i : ℂ)⁻¹) • K.adjoint (u i) by
    rw [hS.adjoint_apply_left i, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hS.sigma_pos i).ne'), one_smul]]
  exact K.kerᗮ.smul_mem _ (K.adjoint_apply_mem_orthogonal_ker (u i))

/-- The closed linear span of the right singular vectors equals `(ker K)ᗮ`. -/
theorem IsSingularSystem.topologicalClosure_span_right_eq_ker_orthogonal
    (hS : IsSingularSystem K σ v u) :
    (Submodule.span ℂ (Set.range v)).topologicalClosure = K.kerᗮ := by
  refine le_antisymm ((Submodule.span ℂ (Set.range v)).topologicalClosure_minimal ?_
    K.ker.isClosed_orthogonal) hS.ker_orthogonal_le
  rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hS.right_mem_ker_orthogonal i

private lemma orthonormal_kerOrthogonalSubtype (hS : IsSingularSystem K σ v u) :
    Orthonormal ℂ (fun i : ι ↦ (⟨v i, hS.right_mem_ker_orthogonal i⟩ : K.kerᗮ)) :=
  ⟨fun i ↦ hS.orthonormal_right.1 i, fun {_ _} hij ↦ hS.orthonormal_right.2 hij⟩

private lemma orthogonal_span_kerOrthogonalSubtype_eq_bot (hS : IsSingularSystem K σ v u) :
    (Submodule.span ℂ
        (Set.range (fun i : ι ↦ (⟨v i, hS.right_mem_ker_orthogonal i⟩ : K.kerᗮ))))ᗮ = ⊥ := by
  rw [eq_bot_iff]; intro z hz; rw [Submodule.mem_bot]
  have hz_orth : (z : X) ∈ (Submodule.span ℂ (Set.range v))ᗮ := by
    rw [Submodule.mem_orthogonal']; intro x hx
    refine Submodule.span_induction ?_ (inner_zero_right _)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hx
    rintro _ ⟨i, rfl⟩
    exact (Submodule.mem_orthogonal' _ z).mp hz
      ⟨v i, hS.right_mem_ker_orthogonal i⟩ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← Submodule.orthogonal_closure,
    hS.topologicalClosure_span_right_eq_ker_orthogonal] at hz_orth
  exact Subtype.ext (inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ _).mp hz_orth z.1 z.2))

/-- The right singular vectors lifted to `(ker K)ᗮ` form a `HilbertBasis` of `(ker K)ᗮ`. -/
def IsSingularSystem.kerOrthogonalBasis (hS : IsSingularSystem K σ v u) :
    HilbertBasis ι ℂ K.kerᗮ :=
  have : CompleteSpace K.kerᗮ := K.ker.isClosed_orthogonal.completeSpace_coe
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_kerOrthogonalSubtype hS)
    (orthogonal_span_kerOrthogonalSubtype_eq_bot hS)

@[simp, grind =]
theorem IsSingularSystem.coe_kerOrthogonalBasis_apply (hS : IsSingularSystem K σ v u) (i : ι) :
    ((hS.kerOrthogonalBasis i : K.kerᗮ) : X) = v i := by
  have : CompleteSpace K.kerᗮ := K.ker.isClosed_orthogonal.completeSpace_coe
  unfold IsSingularSystem.kerOrthogonalBasis
  exact congrArg Subtype.val (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i)

/-- Expansion of `K.kerᗮ.starProjection x` along the right singular vectors. -/
theorem IsSingularSystem.hasSum_starProjection_ker_orthogonal (hS : IsSingularSystem K σ v u)
    (x : X) : HasSum (fun i : ι ↦ ⟪v i, x⟫_ℂ • v i) (K.kerᗮ.starProjection x) := by
  have : CompleteSpace K.kerᗮ := K.ker.isClosed_orthogonal.completeSpace_coe
  simpa only [Submodule.subtypeL_apply, map_smul, Submodule.coe_smul_of_tower,
    hS.coe_kerOrthogonalBasis_apply, Submodule.coe_orthogonalProjectionOnto_apply] using
    K.kerᗮ.subtypeL.hasSum (hS.kerOrthogonalBasis.hasSum_orthogonalProjectionOnto x)

/-- Every `x ∈ (ker K)ᗮ` expands unconditionally as `∑ᵢ ⟪v i, x⟫ • v i`. -/
theorem IsSingularSystem.hasSum_right_of_mem_ker_orthogonal (hS : IsSingularSystem K σ v u)
    {x : X} (hx : x ∈ K.kerᗮ) : HasSum (fun i : ι ↦ ⟪v i, x⟫_ℂ • v i) x := by
  have : CompleteSpace K.kerᗮ := K.ker.isClosed_orthogonal.completeSpace_coe
  simpa only [Submodule.starProjection_eq_self_iff.mpr hx] using
    hS.hasSum_starProjection_ker_orthogonal x

/-- Singular value expansion `K x = ∑ᵢ σ i ⟪v i, x⟫ • u i`. -/
theorem IsSingularSystem.hasSum_apply (hS : IsSingularSystem K σ v u) (x : X) :
    HasSum (fun i : ι ↦ ((σ i : ℂ) * ⟪v i, x⟫_ℂ) • u i) (K x) := by
  have hmap := K.hasSum (hS.hasSum_starProjection_ker_orthogonal x)
  rw [apply_starProjection_ker_orthogonal K x] at hmap
  exact hmap.congr_fun fun i ↦ by rw [map_smul, hS.apply_right i, smul_smul, mul_comm]

/-- `m ∈ ker K*` iff `⟪u i, m⟫ = 0` for all `i`. -/
theorem IsSingularSystem.mem_ker_adjoint_iff (hS : IsSingularSystem K σ v u) (m : Y) :
    m ∈ K.adjoint.ker ↔ ∀ i : ι, ⟪u i, m⟫_ℂ = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun hm i ↦ ?_, fun hm ↦ ?_⟩
  · have h1 : ⟪v i, K.adjoint m⟫_ℂ = 0 := by rw [hm, inner_zero_right]
    rw [K.adjoint_inner_right, hS.apply_right i, inner_smul_left, Complex.conj_ofReal] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr (hS.sigma_pos i).ne')
  · have hsum := hS.hasSum_right_of_mem_ker_orthogonal (K.adjoint_apply_mem_orthogonal_ker m)
    rw [show (fun i : ι ↦ ⟪v i, K.adjoint m⟫_ℂ • v i) = fun _ ↦ 0 from funext fun i ↦ by
      rw [K.adjoint_inner_right, hS.apply_right i, inner_smul_left, hm i, mul_zero, zero_smul]]
      at hsum
    exact hsum.unique hasSum_zero

end BasicProperties

/-! ### Normal equations, Picard solvability criterion, and best-approximate series -/

/-- Normal-equation characterization: `g` minimizes `‖K h - m‖` iff `K* (K g - m) = 0`. -/
theorem isLeastSquaresSolution_iff_adjoint_sub_eq_zero (K : X →L[ℂ] Y) (m : Y) (g : X) :
    IsLeastSquaresSolution K m g ↔ K.adjoint (K g - m) = 0 := by
  have hrev : (∀ h : X, ‖K g - m‖ ≤ ‖K h - m‖) ↔ ∀ h : X, ‖m - K g‖ ≤ ‖m - K h‖ := by
    simp only [norm_sub_rev]
  rw [isLeastSquaresSolution_def, hrev, K.forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero,
    ← neg_sub (K g) m, map_neg, neg_eq_zero]

/-- `g` is a best-approximate solution of `K g = m` iff it is least-squares and `g ∈ (ker K)ᗮ`. -/
theorem isBestApproxSolution_iff_mem_ker_orthogonal (K : X →L[ℂ] Y) (m : Y) (g : X) :
    IsBestApproxSolution K m g ↔ IsLeastSquaresSolution K m g ∧ g ∈ K.kerᗮ := by
  have : CompleteSpace K.kerᗮ := K.ker.isClosed_orthogonal.completeSpace_coe
  refine ⟨fun ⟨hls, hmin⟩ ↦ ⟨hls, ?_⟩, fun ⟨hls, hg_orth⟩ ↦ ⟨hls, fun g' hls' ↦ ?_⟩⟩
  · set g₀ : X := K.kerᗮ.starProjection g
    have hg₀_mem : g₀ ∈ K.kerᗮ := K.kerᗮ.starProjection_apply_mem g
    have hKg₀ : K g₀ = K g := apply_starProjection_ker_orthogonal K g
    have hle : ‖g‖ ≤ ‖g₀‖ := hmin g₀ fun h ↦ by rw [hKg₀]; exact hls h
    have hker : g - g₀ ∈ K.ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hKg₀, sub_self]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero g₀ (g - g₀)
      ((Submodule.mem_orthogonal' _ _).mp hg₀_mem _ hker)
    rw [add_sub_cancel] at hpyth
    have hsub0 : ‖g - g₀‖ = 0 := by nlinarith [norm_nonneg g, norm_nonneg g₀, norm_nonneg (g - g₀)]
    rwa [sub_eq_zero.mp (norm_eq_zero.mp hsub0)]
  · have hKg := (isLeastSquaresSolution_iff_adjoint_sub_eq_zero K m g).mp hls
    have hKg' := (isLeastSquaresSolution_iff_adjoint_sub_eq_zero K m g').mp hls'
    have hdiff_ker : g' - g ∈ K.ker := by
      rw [← K.ker_adjoint_comp_self, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply, show K (g' - g) = (K g' - m) - (K g - m) by
          rw [map_sub]; abel, map_sub, hKg', hKg, sub_self]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero g (g' - g)
      ((Submodule.mem_orthogonal' _ _).mp hg_orth _ hdiff_ker)
    rw [add_sub_cancel] at hpyth
    nlinarith [norm_nonneg g, norm_nonneg g', sq_nonneg ‖g' - g‖]

section PicardTheorem

variable {K : X →L[ℂ] Y} {σ : ι → ℝ} {v : ι → X} {u : ι → Y}

/-- If `g` is a least-squares solution of `K g = m`, then `⟪v i, g⟫ = (σ i)⁻¹ * ⟪u i, m⟫`. -/
theorem IsSingularSystem.inner_right_of_isLeastSquaresSolution (hS : IsSingularSystem K σ v u)
    {m : Y} {g : X} (hg : IsLeastSquaresSolution K m g) (i : ι) :
    ⟪v i, g⟫_ℂ = (σ i : ℂ)⁻¹ * ⟪u i, m⟫_ℂ := by
  have hne : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hS.sigma_pos i).ne'
  have h0 : ⟪v i, K.adjoint (K g - m)⟫_ℂ = 0 := by
    rw [(isLeastSquaresSolution_iff_adjoint_sub_eq_zero K m g).mp hg, inner_zero_right]
  have h1 : ⟪v i, K.adjoint (K g)⟫_ℂ = ⟪v i, K.adjoint m⟫_ℂ := by
    rwa [map_sub, inner_sub_right, sub_eq_zero] at h0
  rw [K.adjoint_inner_right, ← K.adjoint_inner_left g (K (v i)), hS.adjoint_comp_self_apply i,
    inner_smul_left, map_pow, Complex.conj_ofReal, K.adjoint_inner_right, hS.apply_right i,
    inner_smul_left, Complex.conj_ofReal] at h1
  calc ⟪v i, g⟫_ℂ
      = ((σ i : ℂ) ^ 2)⁻¹ * (((σ i : ℂ) ^ 2) * ⟪v i, g⟫_ℂ) := by
        rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hne)]
    _ = (σ i : ℂ)⁻¹ * ⟪u i, m⟫_ℂ := by rw [h1]; field_simp [hne]

private lemma memℓp_inv_sigma_mul_inner (hS : IsSingularSystem K σ v u) {m : Y}
    (hP : Summable (fun i : ι ↦ (‖⟪u i, m⟫_ℂ‖ / σ i) ^ 2)) :
    Memℓp (fun i : ι ↦ (σ i : ℂ)⁻¹ * ⟪u i, m⟫_ℂ) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  exact hP.congr fun i ↦ by
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (hS.sigma_pos i).le, inv_mul_eq_div]

/-- **Picard criterion for least-squares solvability**: for a singular system `(σ, v, u)` of `K`,
a least-squares solution of `K g = m` exists if and only if `∑ᵢ (‖⟪u i, m⟫‖ / σ i) ^ 2 < ∞`. -/
theorem IsSingularSystem.exists_isLeastSquaresSolution_iff (hS : IsSingularSystem K σ v u)
    (m : Y) :
    (∃ g : X, IsLeastSquaresSolution K m g) ↔
      Summable (fun i : ι ↦ (‖⟪u i, m⟫_ℂ‖ / σ i) ^ 2) := by
  classical
  have : CompleteSpace K.kerᗮ := K.ker.isClosed_orthogonal.completeSpace_coe
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hpic ↦ ?_⟩
  · exact ((hS.kerOrthogonalBasis.summable_norm_sq_inner
      (K.kerᗮ.orthogonalProjectionOnto g)).congr fun i ↦ by
        rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
          hS.coe_kerOrthogonalBasis_apply]).congr fun i ↦ by
      rw [hS.inner_right_of_isLeastSquaresSolution hg i, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (hS.sigma_pos i).le, inv_mul_eq_div]
  · let c : lp (fun _ : ι ↦ ℂ) 2 :=
      ⟨fun i : ι ↦ (σ i : ℂ)⁻¹ * ⟪u i, m⟫_ℂ, memℓp_inv_sigma_mul_inner hS hpic⟩
    let g_sub : K.kerᗮ := hS.kerOrthogonalBasis.repr.symm c
    refine ⟨(g_sub : X), (isLeastSquaresSolution_iff_adjoint_sub_eq_zero K m _).mpr ?_⟩
    have hsum_Kg := K.hasSum (K.kerᗮ.subtypeL.hasSum (hS.kerOrthogonalBasis.hasSum_repr_symm c))
    have hcoord : ∀ i : ι, ⟪u i, K (g_sub : X)⟫_ℂ = ⟪u i, m⟫_ℂ := fun i ↦ by
      have hinner := (innerSL ℂ (u i)).hasSum hsum_Kg
      rw [show (fun j : ι ↦
          (innerSL ℂ (u i)) (K (K.kerᗮ.subtypeL (c j • hS.kerOrthogonalBasis j)))) =
          fun j : ι ↦ if j = i then ⟪u i, m⟫_ℂ else 0 from funext fun j ↦ by
        have hne : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hS.sigma_pos j).ne'
        rw [Submodule.subtypeL_apply, Submodule.coe_smul_of_tower, hS.coe_kerOrthogonalBasis_apply,
          map_smul, hS.apply_right j, smul_smul, innerSL_apply_apply, inner_smul_right,
          show c j * (σ j : ℂ) = ⟪u j, m⟫_ℂ from
            mul_comm (c j) _ ▸ mul_inv_cancel_left₀ hne ⟪u j, m⟫_ℂ]
        by_cases hji : j = i
        · subst hji; rw [inner_self_eq_norm_sq_to_K, hS.orthonormal_left.1 j]; simp
        · rw [hS.orthonormal_left.2 (Ne.symm hji), mul_zero]; simp [hji]] at hinner
      simpa only [innerSL_apply_apply, Submodule.subtypeL_apply] using
        hinner.unique (hasSum_ite_eq i ⟪u i, m⟫_ℂ)
    have hmem_ker : K (g_sub : X) - m ∈ K.adjoint.ker :=
      (hS.mem_ker_adjoint_iff _).mpr fun i ↦ by rw [inner_sub_right, hcoord i, sub_self]
    rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem_ker

/-- Under the Picard condition, `∑ᵢ ((σ i)⁻¹ * ⟪u i, m⟫) • v i` converges unconditionally. -/
theorem IsSingularSystem.hasSum_bestApprox (hS : IsSingularSystem K σ v u) {m : Y}
    (hP : Summable (fun i : ι ↦ (‖⟪u i, m⟫_ℂ‖ / σ i) ^ 2)) :
    HasSum (fun i : ι ↦ ((σ i : ℂ)⁻¹ * ⟪u i, m⟫_ℂ) • v i)
      (∑' i : ι, ((σ i : ℂ)⁻¹ * ⟪u i, m⟫_ℂ) • v i) := by
  have : CompleteSpace K.kerᗮ := K.ker.isClosed_orthogonal.completeSpace_coe
  let c : lp (fun _ : ι ↦ ℂ) 2 :=
    ⟨fun i : ι ↦ (σ i : ℂ)⁻¹ * ⟪u i, m⟫_ℂ, memℓp_inv_sigma_mul_inner hS hP⟩
  exact ((K.kerᗮ.subtypeL.hasSum (hS.kerOrthogonalBasis.hasSum_repr_symm c)).congr_fun fun i ↦ by
    rw [Submodule.subtypeL_apply, Submodule.coe_smul_of_tower,
      hS.coe_kerOrthogonalBasis_apply]).summable.hasSum

/-- **Series representation and uniqueness of the best-approximate solution**: under the Picard
condition `∑ᵢ (‖⟪u i, m⟫‖ / σ i) ^ 2 < ∞`, the series `∑' i, ((σ i)⁻¹ * ⟪u i, m⟫) • v i` is the
unique best-approximate solution of `K g = m`. -/
theorem IsSingularSystem.isBestApproxSolution_tsum (hS : IsSingularSystem K σ v u) {m : Y}
    (hP : Summable (fun i : ι ↦ (‖⟪u i, m⟫_ℂ‖ / σ i) ^ 2)) :
    IsBestApproxSolution K m (∑' i : ι, ((σ i : ℂ)⁻¹ * ⟪u i, m⟫_ℂ) • v i) ∧
      ∀ g' : X, IsBestApproxSolution K m g' →
        g' = ∑' i : ι, ((σ i : ℂ)⁻¹ * ⟪u i, m⟫_ℂ) • v i := by
  have : CompleteSpace K.kerᗮ := K.ker.isClosed_orthogonal.completeSpace_coe
  obtain ⟨g₀, hg₀⟩ := (hS.exists_isLeastSquaresSolution_iff m).mpr hP
  set g_star : X := K.kerᗮ.starProjection g₀
  have hg_star_mem : g_star ∈ K.kerᗮ := K.kerᗮ.starProjection_apply_mem g₀
  have hg_star_ls : IsLeastSquaresSolution K m g_star := fun h ↦ by
    rw [apply_starProjection_ker_orthogonal K g₀]; exact hg₀ h
  have hsum_g_star : HasSum (fun i : ι ↦ ((σ i : ℂ)⁻¹ * ⟪u i, m⟫_ℂ) • v i) g_star :=
    (hS.hasSum_right_of_mem_ker_orthogonal hg_star_mem).congr_fun fun i ↦ by
      rw [hS.inner_right_of_isLeastSquaresSolution hg_star_ls i]
  rw [hsum_g_star.tsum_eq]
  refine ⟨(isBestApproxSolution_iff_mem_ker_orthogonal K m g_star).mpr ⟨hg_star_ls, hg_star_mem⟩,
    fun g' hg' ↦ ?_⟩
  obtain ⟨hg'_ls, hg'_mem⟩ := (isBestApproxSolution_iff_mem_ker_orthogonal K m g').mp hg'
  exact ((hS.hasSum_right_of_mem_ker_orthogonal hg'_mem).congr_fun fun i ↦ by
    rw [hS.inner_right_of_isLeastSquaresSolution hg'_ls i]).unique hsum_g_star

/-- Unique existence of the best-approximate solution under the Picard condition. -/
theorem IsSingularSystem.existsUnique_isBestApproxSolution (hS : IsSingularSystem K σ v u) {m : Y}
    (hP : Summable (fun i : ι ↦ (‖⟪u i, m⟫_ℂ‖ / σ i) ^ 2)) :
    ∃! g : X, IsBestApproxSolution K m g :=
  let ⟨hbest, huniq⟩ := hS.isBestApproxSolution_tsum hP
  ⟨∑' i : ι, ((σ i : ℂ)⁻¹ * ⟪u i, m⟫_ℂ) • v i, hbest, huniq⟩

/-- When `K` has closed range, the Picard condition holds for all `m : Y` and the singular-system
pseudoinverse series equals `K.moorePenrose hK m`. -/
theorem IsSingularSystem.tsum_eq_moorePenrose (hS : IsSingularSystem K σ v u)
    (hK : IsClosed (K.range : Set Y)) (m : Y) :
    Summable (fun i : ι ↦ (‖⟪u i, m⟫_ℂ‖ / σ i) ^ 2) ∧
      (∑' i : ι, ((σ i : ℂ)⁻¹ * ⟪u i, m⟫_ℂ) • v i) = K.moorePenrose hK m := by
  have hls_mp : IsLeastSquaresSolution K m (K.moorePenrose hK m) :=
    K.moorePenrose_isLeastSquares hK m
  have hP := (hS.exists_isLeastSquaresSolution_iff m).mp ⟨K.moorePenrose hK m, hls_mp⟩
  exact ⟨hP, ((hS.isBestApproxSolution_tsum hP).2 (K.moorePenrose hK m)
    ⟨hls_mp, fun _ hx ↦ K.norm_moorePenrose_le_of_isLeastSquares hK hx⟩).symm⟩

end PicardTheorem

end SingularSystem

end Papers.arxiv_2403_16835

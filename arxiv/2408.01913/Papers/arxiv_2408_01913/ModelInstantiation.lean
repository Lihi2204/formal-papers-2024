module

public import Papers.arxiv_2408_01913.AbsenceEigenvalues
public import Papers.arxiv_2408_01913.DynamicalLoc
public import Papers.arxiv_2408_01913.IdsMain

/-!
# Joint Intended-Domain Instantiation (`ModelInstantiation`)

Instantiates all six main theorems of Yunfeng Shi and Li Wen, *Green's function estimates for
quasi-periodic operators on `ℤ^d` with power-law long-range hopping* (`arXiv:2408.01913v2`,
*Advances in Mathematics* 2025, CC0 1.0), simultaneously on the concrete non-trivial `d = 1`
almost-Mathieu / power-law long-range hopping model `(amoPotential, amoOmega, amoHopping 5005)`
constructed in `ModelWitness.lean`.

## Main declarations

- `amo_joint_main_theorems_witness`: proves that on `(amoPotential, amoOmega, amoHopping 5005)`
  with `α₀ = 3 / 2`, `τ = 2`, `γ = 1 / 4`, `α₁ = 5000`, `τ₁ = 7 / 4`, `p = 1`, `μ = 9 / 20`,
  and `E = 1`, there exist a uniform threshold `ε_bound > 0`, a dynamical-localization constant
  `C > 0`, and simultaneous phase parameters `A ∈ (0, 1)` and `θ ∈ [0, 1]` such that for every
  real coupling `|ε| ≤ ε₀ ≤ ε_bound (ε₀ > 0)`, all six headline conclusions hold jointly:
  1. **Theorem 4.2 (`theorem_ind`)** & **Theorem 1.1 (`theorem_ge`)** (multiscale hierarchy and
     quantitative Green's function estimates at `E = 1`);
  2. **Theorem 1.2 (`theorem_apl`)** (pure-point spectrum and `(1 + ‖n‖)^{-5000/60}`
     eigenfunction decay at `θ`);
  3. **Theorem 1.3 (`theorem_adl`)** (`p = 1` polynomial dynamical localization at `(A, θ)`);
  4. **Theorem 1.4 (`theorem_tids`)** (uniform finite-volume IDS oscillation bound,
     infinite-volume convergence, monotonicity, and `(1 / 2 - 9 / 20)`-Hölder continuity);
  5. **Theorem 1.5 (`theorem_aps`)** (absence of eigenvalues for the Aubry dual operator
     `aubryDualOp` at every `x : Fin 1 → ℝ` and every `E : ℂ`).

## Source correspondence

Corresponds to Remark `\ref{v1}` (`ShiWen-manuscript.tex` lines 173–189) and all six main theorems
`\ref{ge}`, `\ref{ind}`, `\ref{apl}`, `\ref{adl}`, `\ref{tids}`, and `\ref{aps}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

section JointModelInstantiation

/-- Simultaneous intended-domain instantiation of `theorem_ind`, `theorem_ge`, `theorem_apl`,
`theorem_adl`, `theorem_tids`, and `theorem_aps` on `(amoPotential, amoOmega, amoHopping 5005)`
(`d = 1`, `R = 1 / 32`, `κ₁ = 2`, `κ₂ = 32`, `α₀ = 3 / 2`, `τ = 2`, `γ = 1 / 4`, `α₁ = 5000`,
`τ₁ = 7 / 4`, `p = 1`, `μ = 9 / 20`, `E = 1`). -/
theorem amo_joint_main_theorems_witness :
    ∃ ε_bound > 0, ∃ C > 0, ∃ A ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      ∀ {ε ε₀ : ℝ}, 0 < ε₀ → ε₀ ≤ ε_bound → |ε| ≤ ε₀ →
        let v := amoPotential
        let ω := amoOmega
        let φ := amoHopping 5005
        let H_op := qpHamiltonian v ω φ (ε : ℂ) (θ : ℂ)
        let hSA := isSelfAdjoint_amoHamiltonian_5005 ε θ
        let η₀ : ℝ := (deltaSeq (1 / 4) ε₀ 1) ^ ((17 : ℝ) / (135 * (9 / 20 : ℝ)))
        -- (1) Multiscale hierarchy & Green's function estimates
        --     (Theorem 4.2 / `\ref{ind}`, Theorem 1.1 / `\ref{ge}`)
        (∃ H : ScaleHierarchy 1,
          (∀ s ≥ 1, SatisfiesPAtScale H (1 / 32) v ω φ (ε : ℂ) 1 2 (1 / 4) ε₀ 5000 s) ∧
          (∀ (s : ℕ) (θ' : ℝ) (Λ : Finset (Fin 1 → ℤ)),
            IsGoodAtScale H ω (1 / 4) ε₀ s θ' Λ →
            IsInvertibleOn (Λ : Set (Fin 1 → ℤ)) (shiftedOp v ω φ (ε : ℂ) (θ' : ℂ) 1) ∧
            sobolevNorm 0 (greenOp (Λ : Set (Fin 1 → ℤ))
              (shiftedOp v ω φ (ε : ℂ) (θ' : ℂ) 1)) <
              ENNReal.ofReal ((deltaSeq (1 / 4) ε₀ s) ^ (-(32 : ℝ) / 15)))) ∧
        -- (2) Arithmetic power-law localization (Theorem 1.2 / `\ref{apl}`)
        ((H_op.realSpectralPVM hSA).purePointSubspace = ⊤ ∧
          ∀ (E : ℝ) (ψ : L2Lattice 1), H_op ψ = (E : ℂ) • ψ →
            ∃ C_ψ > 0, ∀ n : Fin 1 → ℤ, ‖ψ n‖ ≤ C_ψ * (1 + ‖n‖) ^ (-(5000 / 60 : ℝ))) ∧
        -- (3) Polynomial dynamical localization at `p = 1` (Theorem 1.3 / `\ref{adl}`)
        (let B_adl : ℝ :=
            C * max (A ^ (-(29 * ((1 : ℝ) + 2 * (1 : ℝ)) / 2)))
                    (ε₀ ^ (-(29 * ((1 : ℝ) + 2 * (1 : ℝ)) / 2)));
          (∀ t : ℝ,
            Summable (fun n : Fin 1 → ℤ ↦
              (1 + ‖n‖) ^ (1 : ℝ) *
                ‖⟪H_op.schrodingerGroup hSA (-t) (deltaBasis (0 : Fin 1 → ℤ)),
                  deltaBasis n⟫_ℂ‖) ∧
            (∑' n : Fin 1 → ℤ,
              (1 + ‖n‖) ^ (1 : ℝ) *
                ‖⟪H_op.schrodingerGroup hSA (-t) (deltaBasis (0 : Fin 1 → ℤ)),
                  deltaBasis n⟫_ℂ‖) ≤ B_adl) ∧
          sSup (Set.range fun t : ℝ ↦
            ∑' n : Fin 1 → ℤ,
              (1 + ‖n‖) ^ (1 : ℝ) *
                ‖⟪H_op.schrodingerGroup hSA (-t) (deltaBasis (0 : Fin 1 → ℤ)),
                  deltaBasis n⟫_ℂ‖) ≤ B_adl) ∧
        -- (4) `(1/2 - μ)`-Hölder continuity of finite/infinite-volume IDS
        --     (Theorem 1.4 / `\ref{tids}`)
        (0 < η₀ ∧
          (∀ η ∈ Set.Ioo (0 : ℝ) η₀, ∃ N₀ : ℕ, ∀ N ≥ N₀,
            (∀ θ' E : ℝ,
              finiteVolumeIDS (latticeBoxFinset (d := 1) N) v ω φ (ε : ℂ) θ' (E + η) -
                finiteVolumeIDS (latticeBoxFinset (d := 1) N) v ω φ (ε : ℂ) θ' (E - η) ≤
                η ^ ((1 : ℝ) / 2 - (9 / 20 : ℝ))) ∧
            sSup (Set.range fun p : ℝ × ℝ ↦
              finiteVolumeIDS (latticeBoxFinset (d := 1) N) v ω φ (ε : ℂ) p.1 (p.2 + η) -
                finiteVolumeIDS (latticeBoxFinset (d := 1) N) v ω φ (ε : ℂ) p.1 (p.2 - η)) ≤
              η ^ ((1 : ℝ) / 2 - (9 / 20 : ℝ))) ∧
          (∀ E θ' : ℝ,
            Filter.Tendsto
              (fun N : ℕ ↦ finiteVolumeIDS (latticeBoxFinset (d := 1) N) v ω φ (ε : ℂ) θ' E)
              Filter.atTop (nhds (integratedDensityOfStates (d := 1) v ω φ (ε : ℂ) E))) ∧
          Monotone (integratedDensityOfStates (d := 1) v ω φ (ε : ℂ)) ∧
          (∀ E₁ E₂ : ℝ, |E₁ - E₂| < 2 * η₀ →
            |integratedDensityOfStates (d := 1) v ω φ (ε : ℂ) E₁ -
              integratedDensityOfStates (d := 1) v ω φ (ε : ℂ) E₂| ≤
              |E₁ - E₂| ^ ((1 : ℝ) / 2 - (9 / 20 : ℝ))) ∧
          HolderWith (⟨max 1 (η₀ ^ (-((1 : ℝ) / 2 - (9 / 20 : ℝ)))), by positivity⟩ : ℝ≥0)
            (⟨(1 : ℝ) / 2 - (9 / 20 : ℝ), by norm_num⟩ : ℝ≥0)
            (integratedDensityOfStates (d := 1) v ω φ (ε : ℂ))) ∧
        -- (5) Absence of eigenvalues for the Aubry dual operator (Theorem 1.5 / `\ref{aps}`)
        (∀ x : Fin 1 → ℝ, ∀ E : ℂ,
          ¬ Module.End.HasEigenvalue
            (aubryDualOp v ω φ (ε : ℂ) x : Module.End ℂ (lp (fun _ : ℤ ↦ ℂ) 2)) E) := by
  let W_norm : ℝ := (sobolevNorm (5000 + 3 / 2) (hoppingOp (amoHopping 5005))).toReal
  have hW_eq :
      sobolevNorm (5000 + 3 / 2) (hoppingOp (amoHopping 5005)) = ENNReal.ofReal W_norm :=
    (ENNReal.ofReal_toReal sobolevNorm_hoppingOp_amoHopping_5005_lt_top.ne).symm
  have hW0 : 0 ≤ W_norm := ENNReal.toReal_nonneg
  have hv := isCosineTypePotentialOn_amoPotential
  have hω := isDiophantine_amoOmega
  have hφ := amoHopping_l1_lt_top (by norm_num : (1 : ℝ) < 5005)
  obtain ⟨θ₀, hθ₀, hE0⟩ :=
    amoPotential_one_mem_image_complexStrip (by norm_num : (0 : ℝ) ≤ 1 / 32)
  obtain ⟨A, hA, θ, hθ_Icc, hdp, hfin⟩ := exists_joint_localization_phase_amoOmega
  obtain ⟨ε_ge, hε_ge, hGE⟩ := theorem_ge (d := 1) hv le_rfl
    (by norm_num : ((1 : ℕ) : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
    (by norm_num : 2200 * 2 < (5000 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 4) hW0
  obtain ⟨ε_apl, hε_apl, hAPL⟩ := theorem_apl (d := 1) hv le_rfl
    (by norm_num : ((1 : ℕ) : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
    (by norm_num : 2200 * 2 < (5000 : ℝ)) (by norm_num : ((1 : ℕ) : ℝ) < 7 / 4)
    (by norm_num : (7 / 4 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 4) hW0
  obtain ⟨ε_adl, hε_adl, hADL_p⟩ := theorem_adl (d := 1) hv le_rfl
    (by norm_num : ((1 : ℕ) : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
    (by norm_num : 2200 * 2 < (5000 : ℝ)) (by norm_num : ((1 : ℕ) : ℝ) < 7 / 4)
    (by norm_num : (7 / 4 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 4) hW0
  obtain ⟨C, hC_pos, hADL⟩ := hADL_p (p := 1) one_pos (by norm_num)
  obtain ⟨ε_ids, hε_ids, hIDS⟩ := theorem_tids (d := 1) hv le_rfl
    (by norm_num : ((1 : ℕ) : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
    (by norm_num : 2200 * 2 < (5000 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 4) hW0
  obtain ⟨ε_aps, hε_aps, hAPS⟩ := theorem_aps (d := 1) hv le_rfl
    (by norm_num : ((1 : ℕ) : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
    (by norm_num : 2200 * 2 < (5000 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 4) hW0
  let ε_bound : ℝ := min (min ε_ge ε_apl) (min ε_adl (min ε_ids ε_aps))
  refine ⟨ε_bound, by dsimp only [ε_bound]; positivity, C, hC_pos, A, hA, θ, hθ_Icc, ?_⟩
  intro ε ε₀ hε₀ hle hε
  have hεC : ‖(ε : ℂ)‖ ≤ ε₀ := by simpa [Complex.norm_real, Real.norm_eq_abs] using hε
  have hle_ge : ε₀ ≤ ε_ge := (hle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hle_apl : ε₀ ≤ ε_apl := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hle_adl : ε₀ ≤ ε_adl := (hle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hle_ids : ε₀ ≤ ε_ids :=
    ((hle.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hle_aps : ε₀ ≤ ε_aps :=
    ((hle.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨H, _, hP, _, hGood, _⟩ := hGE hω hφ hW_eq.le hε₀ hle_ge hεC hθ₀ hE0.symm
    exact ⟨H, hP, fun s θ' Λ hgood ↦ ⟨(hGood s θ' Λ hgood).1, (hGood s θ' Λ hgood).2.2.1⟩⟩
  · obtain ⟨hpp, hdec, _⟩ :=
      hAPL θ hω hφ hW_eq.le (hεC.trans hle_apl) hfin (isSelfAdjoint_amoHamiltonian_5005 ε θ)
    exact ⟨hpp, hdec⟩
  · simpa using hADL hω hφ hW_eq.le hε₀ hle_adl hεC θ hA.1 hA.2 hdp
      (isSelfAdjoint_amoHamiltonian_5005 ε θ)
  · exact hIDS hω hφ hW_eq.le hε₀ hle_ids hεC
      (fun θ' ↦ isSelfAdjoint_amoHamiltonian_5005 ε θ') (μ := 9 / 20) (by norm_num) (by norm_num)
  · exact hAPS hω hφ hW_eq.le hε₀ hle_aps hεC

end JointModelInstantiation

end Papers.arxiv_2408_01913

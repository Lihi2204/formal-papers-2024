module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alkousa, Fedor Stonyakin, Asmaa
   Abdo, Mohammad Alcheikh, "Optimal Convergence Rate for Mirror Descent Methods with special
   Time-Varying Step Sizes Rules", arXiv:2401.04754, https://arxiv.org/abs/2401.04754. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2401_04754.CompositeMirrorProx
public import Papers.arxiv_2401_04754.Fundamentals

/-!
# Composite Mirror-Descent Model, Algorithm 2, and General Convergence Theorem

This module formalizes the composite optimization setup, Algorithm 2 (`mirrorCDescentRun`), and
the general power-weighted convergence theorem (`theo_main_ineq_mirrorC`) in Lean with standard
axioms for `arXiv:2401.04754` ("Optimal Convergence Rate for Mirror Descent Methods with special
Time-Varying Step Sizes Rules"). Time-varying step-size corollaries, counterexamples, and the
Euclidean benchmark witness live in `Papers.arxiv_2401_04754.CompositeMirror`.

## Main declarations

- Composite problem setup and subproblem equivalence:
  `compositeDom`, `compositeDom_def`, `mem_compositeDom_iff`, `convex_compositeDom`,
  `strongConvexOn_compositeDom`, `compositeObj`, `compositeObj_def`, `compositeObj_apply`,
  `IsCompositeAssumption`, `isCompositeAssumption_def`, `compositeStepObj`, `compositeStepObj_def`,
  `isMinOn_compositeStepObj_Q_iff_univ`.
- Power-weighted averaging and Algorithm 2 trajectories:
  `compositeMirrorAvg`, `compositeMirrorAvg_def`, `compositeMirrorAvg_mem`,
  `compositeMirrorAvg_zero`, `compositeMirrorAvg_neg_one`, `compositeMirrorAvg_canonicalStepSize`,
  `IsMirrorCDescentRun`, `isMirrorCDescentRun_def`, `mirrorCStep`, `mirrorCDescentRun`,
  `mirrorCDescentRun_succ`, `mirrorCDescentRun_isMirrorCDescentRun`.
- Main convergence inequality:
  `compositeStep_variational_ineq`, `compositeStep_decrease`, `convexOn_compositeObj`,
  `theo_main_ineq_mirrorC`, `theo_main_ineq_mirrorC_constructive`.

## Source correspondence

- `mainFullpaper.tex`:
  - `\label{main_constrained_prob_composition}`, `\label{assump_composite_problem}`:
    `compositeDom`, `compositeObj`, `IsCompositeAssumption`.
  - `\label{alg_mirrorC_descent}`: `compositeStepObj`, `IsMirrorCDescentRun`, `mirrorCDescentRun`.
  - `\label{theo_main_ineq_mirrorC}`: `theo_main_ineq_mirrorC`,
    `theo_main_ineq_mirrorC_constructive`.
-/

@[expose] public section

open Filter Finset Set PaperLib
open scoped NNReal Topology

namespace Papers.arxiv_2401_04754

/-! ### Composite Optimization Setup, Algorithm 2, and Main Convergence Theorem -/

section CompositeModelAndAlgorithm

section Setup

section ObjOnly

variable {E : Type*}

/-- Real-valued composite objective `F(z) = (f z).toReal + (h z).toReal` on `compositeDom h ψ`. -/
noncomputable def compositeObj (f h : E → EReal) (z : E) : ℝ :=
  (f z).toReal + (h z).toReal

theorem compositeObj_def (f h : E → EReal) (z : E) :
    compositeObj f h z = (f z).toReal + (h z).toReal := rfl

@[simp, grind =]
theorem compositeObj_apply (f h : E → EReal) (z : E) :
    compositeObj f h z = (f z).toReal + (h z).toReal := rfl

end ObjOnly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The constraint domain `Q = effDom h ∩ subdiffDom ψ` of the composite problem. -/
def compositeDom (h ψ : E → EReal) : Set E := effDom h ∩ subdiffDom ψ

theorem compositeDom_def (h ψ : E → EReal) :
    compositeDom h ψ = effDom h ∩ subdiffDom ψ := rfl

@[simp, grind =]
theorem mem_compositeDom_iff {h ψ : E → EReal} {x : E} :
    x ∈ compositeDom h ψ ↔ x ∈ effDom h ∧ x ∈ subdiffDom ψ := Iff.rfl

/-- Under `hψ : IsProperClosedConvex ψ`, `hψ_diff`, and `hh : IsProperClosedConvex h` on a
finite-dimensional space, `compositeDom h ψ` is convex. -/
theorem convex_compositeDom [FiniteDimensional ℝ E] {h ψ : E → EReal}
    (hh : IsProperClosedConvex h) (hψ : IsProperClosedConvex ψ)
    (hψ_diff : ∀ x ∈ subdiffDom ψ,
      x ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun z ↦ (ψ z).toReal) x) :
    Convex ℝ (compositeDom h ψ) :=
  hh.convex_effDom.inter (convex_subdiffDom_of_diff hψ hψ_diff)

/-- Restriction of `StrongConvexOn (effDom h ∩ effDom ψ) σ` to `compositeDom h ψ`. -/
theorem strongConvexOn_compositeDom [FiniteDimensional ℝ E] {h ψ : E → EReal} {σ : ℝ}
    (hh : IsProperClosedConvex h) (hψ : IsProperClosedConvex ψ)
    (hψ_diff : ∀ x ∈ subdiffDom ψ,
      x ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun z ↦ (ψ z).toReal) x)
    (hψ_sc : StrongConvexOn (effDom h ∩ effDom ψ) σ (fun z ↦ (ψ z).toReal)) :
    StrongConvexOn (compositeDom h ψ) σ (fun z ↦ (ψ z).toReal) :=
  ⟨convex_compositeDom hh hψ hψ_diff, fun a ha b hb _ _ hc₁ hc₂ hc12 ↦
    hψ_sc.2 ⟨ha.1, interior_subset (hψ_diff a ha.2).1⟩
      ⟨hb.1, interior_subset (hψ_diff b hb.2).1⟩ hc₁ hc₂ hc12⟩

/-- Standing composite assumptions on `f`, `h`, and `M_f`:
1. `f` and `h` are proper, closed, and convex;
2. `effDom h ⊆ interior (effDom f)`;
3. `f` is `M_f`-Lipschitz continuous on `effDom h` with `0 < M_f`. -/
def IsCompositeAssumption (f h : E → EReal) (M_f : ℝ) : Prop :=
  IsProperClosedConvex f ∧ IsProperClosedConvex h ∧ effDom h ⊆ interior (effDom f) ∧ 0 < M_f ∧
    ∀ u ∈ effDom h, ∀ v ∈ effDom h, |(f u).toReal - (f v).toReal| ≤ M_f * ‖u - v‖

theorem isCompositeAssumption_def (f h : E → EReal) (M_f : ℝ) :
    IsCompositeAssumption f h M_f ↔
      IsProperClosedConvex f ∧ IsProperClosedConvex h ∧ effDom h ⊆ interior (effDom f) ∧
        0 < M_f ∧ ∀ u ∈ effDom h, ∀ v ∈ effDom h,
          |(f u).toReal - (f v).toReal| ≤ M_f * ‖u - v‖ := Iff.rfl

theorem IsCompositeAssumption.hf {f h : E → EReal} {M_f : ℝ}
    (hA : IsCompositeAssumption f h M_f) : IsProperClosedConvex f := hA.1

theorem IsCompositeAssumption.hh {f h : E → EReal} {M_f : ℝ}
    (hA : IsCompositeAssumption f h M_f) : IsProperClosedConvex h := hA.2.1

theorem IsCompositeAssumption.dom_subset {f h : E → EReal} {M_f : ℝ}
    (hA : IsCompositeAssumption f h M_f) : effDom h ⊆ interior (effDom f) := hA.2.2.1

theorem IsCompositeAssumption.M_pos {f h : E → EReal} {M_f : ℝ}
    (hA : IsCompositeAssumption f h M_f) : 0 < M_f := hA.2.2.2.1

theorem IsCompositeAssumption.lipschitzOn {f h : E → EReal} {M_f : ℝ}
    (hA : IsCompositeAssumption f h M_f) :
    ∀ u ∈ effDom h, ∀ v ∈ effDom h, |(f u).toReal - (f v).toReal| ≤ M_f * ‖u - v‖ := hA.2.2.2.2

/-- The real-valued composite mirror-descent subproblem objective on `compositeDom h ψ`:
`x ↦ γ * g x + γ * (h x).toReal + Optimization.erealBregmanDiv ψ x xk`. -/
noncomputable def compositeStepObj (ψ h : E → EReal) (γ : ℝ) (g : StrongDual ℝ E)
    (xk x : E) : ℝ :=
  γ * g x + γ * (h x).toReal + Optimization.erealBregmanDiv ψ x xk

theorem compositeStepObj_def (ψ h : E → EReal) (γ : ℝ) (g : StrongDual ℝ E) (xk x : E) :
    compositeStepObj ψ h γ g xk x =
      γ * g x + γ * (h x).toReal + Optimization.erealBregmanDiv ψ x xk := rfl

/-- Minimizing `compositeStepObj ψ h γ g xk` over `Q = compositeDom h ψ` is equivalent to
minimizing the extended-real objective `z ↦ ((γ * g z : ℝ) : EReal) + γ * h z +
erealBregmanPart ψ xk z` globally over `E` whenever `subdiffDom h ⊆ subdiffDom ψ`. -/
theorem isMinOn_compositeStepObj_Q_iff_univ [FiniteDimensional ℝ E] {ψ h : E → EReal}
    (hψ : IsProperClosedConvex ψ)
    (hψ_diff : ∀ x ∈ subdiffDom ψ,
      x ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun z ↦ (ψ z).toReal) x)
    (hh : IsProperClosedConvex h) (hsub : subdiffDom h ⊆ subdiffDom ψ)
    {γ : ℝ} (hγ : 0 < γ) (g : StrongDual ℝ E) {xk a : E} (hxk : xk ∈ subdiffDom ψ) :
    (a ∈ compositeDom h ψ ∧ IsMinOn (compositeStepObj ψ h γ g xk) (compositeDom h ψ) a) ↔
      IsMinOn (fun z ↦ (((γ * g z : ℝ) : EReal) + (γ : EReal) * h z) +
        erealBregmanPart ψ xk z) Set.univ a := by
  let φ : E → EReal := fun z ↦ ((γ * g z : ℝ) : EReal) + (γ : EReal) * h z
  have hφ : IsProperClosedConvex φ := isProperClosedConvex_add_linear_smul_pos hh hγ g
  have hsub_φ : subdiffDom φ ⊆ subdiffDom ψ := by
    dsimp only [φ]; rw [subdiffDom_add_linear_smul_pos hh hγ g]; exact hsub
  have heff_φ : effDom φ = effDom h := effDom_add_linear_smul_pos hγ g
  have hval : ∀ z ∈ effDom h ∩ effDom ψ,
      φ z + erealBregmanPart ψ xk z = ((compositeStepObj ψ h γ g xk z : ℝ) : EReal) := by
    intro z ⟨hz_h, hz_ψ⟩
    dsimp only [φ]
    rw [erealBregmanPart_of_mem hz_ψ, ← EReal.coe_toReal hz_h.2 hz_h.1, ← EReal.coe_mul,
      ← EReal.coe_add, ← EReal.coe_add, compositeStepObj_def]
  have hQ_sub : compositeDom h ψ ⊆ effDom h ∩ effDom ψ := fun z hz ↦
    ⟨hz.1, interior_subset (hψ_diff z hz.2).1⟩
  constructor
  · rintro ⟨haQ, ha_min⟩ z _
    by_cases hz : z ∈ effDom h ∩ effDom ψ
    · have ha_le : φ a + erealBregmanPart ψ xk a ≤ φ z + erealBregmanPart ψ xk z := by
        rw [hval a (hQ_sub haQ), hval z hz, EReal.coe_le_coe_iff]
        obtain ⟨x₁, hx₁⟩ := hh.exists_ne_top
        obtain ⟨x₀, hx₀_ri⟩ :=
          Set.Nonempty.intrinsicInterior hh.convex_effDom ⟨x₁, hh.ne_bot x₁, hx₁⟩
        have hx₀_h : x₀ ∈ subdiffDom h :=
          intrinsicInterior_effDom_subset_subdiffDom hh.ne_bot hh.convex_epigraph hx₀_ri
        have hx₀_Q : x₀ ∈ compositeDom h ψ := ⟨subdiffDom_subset_effDom h hx₀_h, hsub hx₀_h⟩
        have hconv_step : ConvexOn ℝ (effDom h ∩ effDom ψ) (compositeStepObj ψ h γ g xk) := by
          refine ⟨hh.convex_effDom.inter hψ.convex_effDom, fun u hu v hv c₁ c₂ hc₁ hc₂ hc12 ↦ ?_⟩
          have hch := hh.convexOn_toReal.2 hu.1 hv.1 hc₁ hc₂ hc12
          have hcψ := hψ.convexOn_toReal.2 hu.2 hv.2 hc₁ hc₂ hc12
          simp only [compositeStepObj_def, Optimization.erealBregmanDiv_def, bregmanDivergence_def,
            smul_eq_mul] at hch hcψ ⊢
          have hlin_g : g (c₁ • u + c₂ • v) = c₁ * g u + c₂ * g v := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          have hlin_ψ : (fderiv ℝ (fun w ↦ (ψ w).toReal) xk) ((c₁ • u + c₂ • v) - xk) =
              c₁ * (fderiv ℝ (fun w ↦ (ψ w).toReal) xk) (u - xk) +
                c₂ * (fderiv ℝ (fun w ↦ (ψ w).toReal) xk) (v - xk) := by
            have hcomb : (c₁ • u + c₂ • v) - xk = c₁ • (u - xk) + c₂ • (v - xk) := by
              calc
                (c₁ • u + c₂ • v) - xk = (c₁ • u + c₂ • v) - (c₁ + c₂) • xk := by
                  rw [hc12, one_smul]
                _ = c₁ • (u - xk) + c₂ • (v - xk) := by module
            rw [hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          nlinarith [show c₁ * (ψ xk).toReal + c₂ * (ψ xk).toReal = (ψ xk).toReal by
            rw [← add_mul, hc12, one_mul]]
        have hseg : ∀ t ∈ Ioo (0 : ℝ) 1,
            compositeStepObj ψ h γ g xk a ≤
              (1 - t) * compositeStepObj ψ h γ g xk z + t * compositeStepObj ψ h γ g xk x₀ := by
          intro t ht
          set w : E := (1 - t) • z + t • x₀
          have hw_ri : w ∈ intrinsicInterior ℝ (effDom h) :=
            hh.convex_effDom.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
              hx₀_ri (subset_intrinsicClosure hz.1)
              ⟨t, 1 - t, ht.1, sub_pos.mpr ht.2, add_sub_cancel t 1, by simp [w, add_comm]⟩
          have hw_Q : w ∈ compositeDom h ψ :=
            ⟨intrinsicInterior_subset hw_ri,
              hsub (intrinsicInterior_effDom_subset_subdiffDom hh.ne_bot hh.convex_epigraph hw_ri)⟩
          have h1 : compositeStepObj ψ h γ g xk a ≤ compositeStepObj ψ h γ g xk w := ha_min hw_Q
          have h2 := hconv_step.2 hz (hQ_sub hx₀_Q) (sub_nonneg.mpr ht.2.le) ht.1.le
            (sub_add_cancel 1 t)
          simp only [smul_eq_mul] at h2
          exact h1.trans h2
        have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * compositeStepObj ψ h γ g xk z +
            t * compositeStepObj ψ h γ g xk x₀) (𝓝[>] 0)
            (𝓝 (compositeStepObj ψ h γ g xk z)) := by
          have hlim0 : Tendsto (fun t : ℝ ↦ (1 - t) * compositeStepObj ψ h γ g xk z +
              t * compositeStepObj ψ h γ g xk x₀) (𝓝 (0 : ℝ))
              (𝓝 ((1 - 0) * compositeStepObj ψ h γ g xk z +
                0 * compositeStepObj ψ h γ g xk x₀)) :=
            (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id).mul_const
              (compositeStepObj ψ h γ g xk z)).add
              (tendsto_id.mul_const (compositeStepObj ψ h γ g xk x₀))
          simpa using hlim0.mono_left nhdsWithin_le_nhds
        exact ge_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hseg)
      exact ha_le
    · have htop : φ z + erealBregmanPart ψ xk z = ⊤ := by
        by_cases hzh : z ∈ effDom h
        · have hzψ : z ∉ effDom ψ := fun h ↦ hz ⟨hzh, h⟩
          rw [erealBregmanPart_of_notMem hzψ, EReal.add_top_of_ne_bot (hφ.ne_bot z)]
        · have hzφ : z ∉ effDom φ := by rwa [heff_φ]
          have hφ_top : φ z = ⊤ := by by_contra hne; exact hzφ ⟨hφ.ne_bot z, hne⟩
          have hG := isProperClosedConvex_erealBregmanPart hψ (interior_subset (hψ_diff xk hxk).1)
          rw [hφ_top, EReal.top_add_of_ne_bot (hG.ne_bot z)]
      change φ a + erealBregmanPart ψ xk a ≤ φ z + erealBregmanPart ψ xk z
      rw [htop]; exact le_top
  · intro ha_min
    obtain ⟨ha_φ, ha_ψ, -⟩ := lemma_mirrorC_of_isMinOn hψ hψ_diff hφ hsub_φ hxk ha_min
    rw [heff_φ] at ha_φ
    refine ⟨⟨ha_φ, ha_ψ⟩, fun z hz ↦ ?_⟩
    have hm : φ a + erealBregmanPart ψ xk a ≤ φ z + erealBregmanPart ψ xk z :=
      ha_min (Set.mem_univ z)
    rwa [hval a (hQ_sub ⟨ha_φ, ha_ψ⟩), hval z (hQ_sub hz), EReal.coe_le_coe_iff] at hm

/-- Ergodic weighted average `compositeMirrorAvg γ m N x` with weights `(γ k) ^ (-m)` over
`k ∈ Finset.Icc 1 N`. -/
noncomputable def compositeMirrorAvg (γ : ℕ → ℝ) (m : ℝ) (N : ℕ) (x : ℕ → E) : E :=
  weightedAvg (Finset.Icc 1 N) (fun k ↦ (γ k) ^ (-m)) x

theorem compositeMirrorAvg_def (γ : ℕ → ℝ) (m : ℝ) (N : ℕ) (x : ℕ → E) :
    compositeMirrorAvg γ m N x = weightedAvg (Finset.Icc 1 N) (fun k ↦ (γ k) ^ (-m)) x := rfl

theorem compositeMirrorAvg_mem {Q : Set E} (hQ : Convex ℝ Q) {γ : ℕ → ℝ} (m : ℝ) {N : ℕ}
    (hN : 1 ≤ N) (hγ_pos : ∀ k ∈ Finset.Icc 1 N, 0 < γ k) {x : ℕ → E}
    (hx : ∀ k ∈ Finset.Icc 1 N, x k ∈ Q) :
    compositeMirrorAvg γ m N x ∈ Q :=
  weightedAvg_mem_of_pos hQ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
    (fun k hk ↦ Real.rpow_pos_of_pos (hγ_pos k hk) (-m)) hx

@[simp, grind =]
theorem compositeMirrorAvg_zero (γ : ℕ → ℝ) (N : ℕ) (x : ℕ → E) :
    compositeMirrorAvg γ 0 N x =
      ((Finset.Icc 1 N).card : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 N, x k := by
  rw [compositeMirrorAvg_def, weightedAvg_rpow_zero]

@[simp, grind =]
theorem compositeMirrorAvg_neg_one (γ : ℕ → ℝ) (N : ℕ) (x : ℕ → E) :
    compositeMirrorAvg γ (-1) N x = weightedAvg (Finset.Icc 1 N) γ x := by
  rw [compositeMirrorAvg_def, weightedAvg_rpow_neg_one]

theorem compositeMirrorAvg_canonicalStepSize {σ M : ℝ} (hσ : 0 < σ) (hM : 0 < M)
    (m : ℝ) (N : ℕ) (x : ℕ → E) :
    compositeMirrorAvg (canonicalStepSize σ M) m N x =
      weightedAvg (Finset.Icc 1 N) (fun k ↦ (Real.sqrt (k : ℝ)) ^ m) x :=
  weightedAvg_canonicalStepSize_rpow hσ hM (fun _ hk ↦ (Finset.mem_Icc.mp hk).1) m x

theorem compositeMirrorAvg_canonicalStepSize_neg_one {σ M : ℝ} (hσ : 0 < σ) (hM : 0 < M)
    (N : ℕ) (x : ℕ → E) :
    compositeMirrorAvg (canonicalStepSize σ M) (-1) N x =
      weightedAvg (Finset.Icc 1 N) (fun k ↦ (Real.sqrt (k : ℝ))⁻¹) x := by
  simpa [Real.rpow_neg_one] using compositeMirrorAvg_canonicalStepSize hσ hM (-1) N x

/-- Predicate characterizing an `N`-step composite mirror-descent trajectory `x` with step sizes
`γ` and subgradient choices `df` on `Q = compositeDom h ψ`. -/
def IsMirrorCDescentRun (ψ f h : E → EReal) (γ : ℕ → ℝ) (df : ℕ → StrongDual ℝ E)
    (x : ℕ → E) (N : ℕ) : Prop :=
  x 1 ∈ compositeDom h ψ ∧
    ∀ k ∈ Finset.Icc 1 N,
      x k ∈ compositeDom h ψ ∧
      x (k + 1) ∈ compositeDom h ψ ∧
      df k ∈ normedSubdiff f (x k) ∧
      IsMinOn (compositeStepObj ψ h (γ k) (df k) (x k)) (compositeDom h ψ) (x (k + 1))

theorem isMirrorCDescentRun_def (ψ f h : E → EReal) (γ : ℕ → ℝ) (df : ℕ → StrongDual ℝ E)
    (x : ℕ → E) (N : ℕ) :
    IsMirrorCDescentRun ψ f h γ df x N ↔
      x 1 ∈ compositeDom h ψ ∧
        ∀ k ∈ Finset.Icc 1 N,
          x k ∈ compositeDom h ψ ∧
          x (k + 1) ∈ compositeDom h ψ ∧
          df k ∈ normedSubdiff f (x k) ∧
          IsMinOn (compositeStepObj ψ h (γ k) (df k) (x k)) (compositeDom h ψ) (x (k + 1)) :=
  Iff.rfl

theorem IsMirrorCDescentRun.mono {ψ f h : E → EReal} {γ : ℕ → ℝ} {df : ℕ → StrongDual ℝ E}
    {x : ℕ → E} {M N : ℕ} (hrun : IsMirrorCDescentRun ψ f h γ df x N) (hMN : M ≤ N) :
    IsMirrorCDescentRun ψ f h γ df x M :=
  ⟨hrun.1, fun k hk ↦ hrun.2 k (Finset.Icc_subset_Icc_right hMN hk)⟩

/-- One constructive composite mirror-descent update step using `chooseErealSubgrad f xk` and
`mirrorCProx`. -/
noncomputable def mirrorCStep (ψ f h : E → EReal) (γk : ℝ) (xk : E) : E :=
  let g := chooseErealSubgrad f xk
  mirrorCProx ψ (fun z ↦ ((γk * g z : ℝ) : EReal) + (γk : EReal) * h z) xk

theorem mirrorCStep_def (ψ f h : E → EReal) (γk : ℝ) (xk : E) :
    mirrorCStep ψ f h γk xk =
      let g := chooseErealSubgrad f xk
      mirrorCProx ψ (fun z ↦ ((γk * g z : ℝ) : EReal) + (γk : EReal) * h z) xk := rfl

/-- Constructive composite mirror-descent iterate sequence starting from `x 1 = x1`. -/
noncomputable def mirrorCDescentRun (ψ f h : E → EReal)
    (γ : ℕ → ℝ) (x1 : E) : ℕ → E
  | 0 => x1
  | 1 => x1
  | k + 2 => mirrorCStep ψ f h (γ (k + 1)) (mirrorCDescentRun ψ f h γ x1 (k + 1))

@[simp, grind =]
theorem mirrorCDescentRun_zero (ψ f h : E → EReal)
    (γ : ℕ → ℝ) (x1 : E) : mirrorCDescentRun ψ f h γ x1 0 = x1 := rfl

@[simp, grind =]
theorem mirrorCDescentRun_one (ψ f h : E → EReal)
    (γ : ℕ → ℝ) (x1 : E) : mirrorCDescentRun ψ f h γ x1 1 = x1 := rfl

theorem mirrorCDescentRun_add_two (ψ f h : E → EReal)
    (γ : ℕ → ℝ) (x1 : E) (k : ℕ) :
    mirrorCDescentRun ψ f h γ x1 (k + 2) =
      mirrorCStep ψ f h (γ (k + 1)) (mirrorCDescentRun ψ f h γ x1 (k + 1)) := rfl

theorem mirrorCDescentRun_succ (ψ f h : E → EReal)
    (γ : ℕ → ℝ) (x1 : E) {k : ℕ} (hk : 1 ≤ k) :
    mirrorCDescentRun ψ f h γ x1 (k + 1) =
      mirrorCStep ψ f h (γ k) (mirrorCDescentRun ψ f h γ x1 k) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact mirrorCDescentRun_add_two ψ f h γ x1 k'

/-- Under `hψ`, `hψ_diff`, `IsCompositeAssumption`, `subdiffDom h ⊆ subdiffDom ψ`,
`StrongConvexOn (effDom h ∩ effDom ψ) σ (fun z ↦ (ψ z).toReal)` (`0 < σ`), positive step sizes
`γ`, and `x1 ∈ compositeDom h ψ`, every iterate of `mirrorCDescentRun` stays in `compositeDom h ψ`
and `mirrorCDescentRun` satisfies `IsMirrorCDescentRun`. -/
theorem mirrorCDescentRun_isMirrorCDescentRun [FiniteDimensional ℝ E] {ψ f h : E → EReal}
    {σ M_f : ℝ} (γ : ℕ → ℝ) (N : ℕ)
    (hψ : IsProperClosedConvex ψ)
    (hψ_diff : ∀ x ∈ subdiffDom ψ,
      x ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun z ↦ (ψ z).toReal) x)
    (hA : IsCompositeAssumption f h M_f)
    (hsub : subdiffDom h ⊆ subdiffDom ψ) (hσ : 0 < σ)
    (hψ_sc : StrongConvexOn (effDom h ∩ effDom ψ) σ (fun z ↦ (ψ z).toReal))
    (hγ_pos : ∀ k ∈ Finset.Icc 1 N, 0 < γ k)
    {x1 : E} (hx1 : x1 ∈ compositeDom h ψ) :
    IsMirrorCDescentRun ψ f h γ (fun k ↦ chooseErealSubgrad f (mirrorCDescentRun ψ f h γ x1 k))
      (mirrorCDescentRun ψ f h γ x1) N := by
  set x := mirrorCDescentRun ψ f h γ x1
  have hmem : ∀ k : ℕ, 1 ≤ k → k ≤ N + 1 → x k ∈ compositeDom h ψ := by
    intro k hk1 hkN
    induction k, hk1 using Nat.le_induction with
    | base => simpa [x] using hx1
    | succ m hm1 ih =>
      have hm_le : m ≤ N := by omega
      have hxm := ih (by omega)
      have hm_mem : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hm1, hm_le⟩
      have hγm := hγ_pos m hm_mem
      set gm := chooseErealSubgrad f (x m)
      set φm : E → EReal := fun z ↦ ((γ m * gm z : ℝ) : EReal) + (γ m : EReal) * h z
      have hφm := isProperClosedConvex_add_linear_smul_pos hA.hh hγm gm
      have hsubm : subdiffDom φm ⊆ subdiffDom ψ := by
        dsimp only [φm]; rw [subdiffDom_add_linear_smul_pos hA.hh hγm gm]; exact hsub
      have heffm : effDom φm = effDom h := effDom_add_linear_smul_pos hγm gm
      have hscm : StrongConvexOn (effDom φm ∩ effDom ψ) σ (fun z ↦ (ψ z).toReal) := by
        simpa only [heffm] using hψ_sc
      obtain ⟨ha_mem, -⟩ := lemma_mirrorC hψ hψ_diff hφm hsubm hσ hscm hxm.2
      rw [heffm] at ha_mem
      change mirrorCProx ψ φm (x m) ∈ compositeDom h ψ at ha_mem
      simpa only [x, mirrorCDescentRun_succ ψ f h γ x1 hm1, mirrorCStep_def, gm, φm] using ha_mem
  refine ⟨by simpa [x] using hx1, fun k hk ↦ ?_⟩
  obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
  have hxk := hmem k hk1 (by omega)
  have hxk1 := hmem (k + 1) (by omega) (by omega)
  have hγk := hγ_pos k hk
  have hdfk : chooseErealSubgrad f (x k) ∈ normedSubdiff f (x k) :=
    chooseErealSubgrad_mem_normedSubdiff
      (interior_effDom_subset_subdiffDom hA.hf.ne_bot hA.hf.convex_epigraph (hA.dom_subset hxk.1))
  set gk := chooseErealSubgrad f (x k)
  set φk : E → EReal := fun z ↦ ((γ k * gk z : ℝ) : EReal) + (γ k : EReal) * h z
  have hφk := isProperClosedConvex_add_linear_smul_pos hA.hh hγk gk
  have hsubk : subdiffDom φk ⊆ subdiffDom ψ := by
    dsimp only [φk]; rw [subdiffDom_add_linear_smul_pos hA.hh hγk gk]; exact hsub
  have heffk : effDom φk = effDom h := effDom_add_linear_smul_pos hγk gk
  have hsck : StrongConvexOn (effDom φk ∩ effDom ψ) σ (fun z ↦ (ψ z).toReal) := by
    simpa only [heffk] using hψ_sc
  obtain ⟨-, ha_min, -⟩ := lemma_mirrorC hψ hψ_diff hφk hsubk hσ hsck hxk.2
  have hx_eq : x (k + 1) = mirrorCProx ψ φk (x k) := by
    dsimp only [x, φk, gk]
    rw [mirrorCDescentRun_succ ψ f h γ x1 hk1, mirrorCStep_def]
  have hminQ := (isMinOn_compositeStepObj_Q_iff_univ hψ hψ_diff hA.hh hsub hγk gk hxk.2).mpr
    (hx_eq ▸ ha_min)
  exact ⟨hxk, hxk1, hdfk, hminQ.2⟩

/-- Direct one-step variational inequality from `IsMinOn (compositeStepObj ...) (compositeDom h ψ)`:
if `xNext ∈ compositeDom h ψ` minimizes `compositeStepObj ψ h γ g xk` over `compositeDom h ψ`,
then for every `u ∈ compositeDom h ψ`,
`(fderiv ℝ (fun z ↦ (ψ z).toReal) xk - fderiv ℝ (fun z ↦ (ψ z).toReal) xNext) (u - xNext) ≤
  γ * g (u - xNext) + γ * ((h u).toReal - (h xNext).toReal)`. -/
private lemma compositeStep_variational_ineq [FiniteDimensional ℝ E] {ψ h : E → EReal}
    (hψ : IsProperClosedConvex ψ)
    (hψ_diff : ∀ x ∈ subdiffDom ψ,
      x ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun z ↦ (ψ z).toReal) x)
    (hh : IsProperClosedConvex h) {γ : ℝ} (hγ : 0 < γ) (g : StrongDual ℝ E)
    {xk xNext u : E} (hxNext : xNext ∈ compositeDom h ψ) (hu : u ∈ compositeDom h ψ)
    (hmin : IsMinOn (compositeStepObj ψ h γ g xk) (compositeDom h ψ) xNext) :
    (fderiv ℝ (fun z ↦ (ψ z).toReal) xk - fderiv ℝ (fun z ↦ (ψ z).toReal) xNext) (u - xNext) ≤
      γ * g (u - xNext) + γ * ((h u).toReal - (h xNext).toReal) := by
  have hQ_conv : Convex ℝ (compositeDom h ψ) := convex_compositeDom hh hψ hψ_diff
  obtain ⟨-, hdiff_next⟩ := hψ_diff xNext hxNext.2
  let Φ : E → ℝ := compositeStepObj ψ h γ g xk
  have hstep : ∀ t ∈ Ioo (0 : ℝ) 1,
      0 ≤ γ * g (u - xNext) + γ * ((h u).toReal - (h xNext).toReal) +
        (Optimization.erealBregmanDiv ψ (xNext + t • (u - xNext)) xk -
          Optimization.erealBregmanDiv ψ xNext xk) / t := by
    intro t ht
    set w : E := xNext + t • (u - xNext)
    have hw_eq : w = (1 - t) • xNext + t • u := by dsimp only [w]; module
    have hw_Q : w ∈ compositeDom h ψ :=
      hw_eq ▸ hQ_conv hxNext hu (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hΦ_le : Φ xNext ≤ Φ w := hmin hw_Q
    have hh_le : (h w).toReal ≤ (1 - t) * (h xNext).toReal + t * (h u).toReal := by
      rw [hw_eq]
      simpa only [smul_eq_mul] using hh.convexOn_toReal.2 hxNext.1 hu.1
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hg_eq : g w = g xNext + t * g (u - xNext) := by
      dsimp only [w]; rw [map_add, map_smul, smul_eq_mul]
    simp only [Φ, compositeStepObj_def] at hΦ_le
    rw [hg_eq] at hΦ_le
    have hmul : 0 ≤ t * (γ * g (u - xNext) + γ * ((h u).toReal - (h xNext).toReal)) +
        (Optimization.erealBregmanDiv ψ w xk - Optimization.erealBregmanDiv ψ xNext xk) := by
      nlinarith [mul_le_mul_of_nonneg_left hh_le hγ.le]
    have hdiv := div_nonneg hmul ht.1.le
    have ht_ne : t ≠ 0 := ht.1.ne'
    simpa only [add_div, mul_div_cancel_left₀ _ ht_ne] using hdiv
  let breg : E → ℝ := fun z ↦ Optimization.erealBregmanDiv ψ z xk
  have hbreg_deriv : HasFDerivAt breg
      (fderiv ℝ (fun z ↦ (ψ z).toReal) xNext - fderiv ℝ (fun z ↦ (ψ z).toReal) xk) xNext := by
    have h1 : HasFDerivAt (fun z ↦ (ψ z).toReal - (ψ xk).toReal)
        (fderiv ℝ (fun z ↦ (ψ z).toReal) xNext) xNext := hdxNext_sub xk hdiff_next
    have h2 : HasFDerivAt (fun z ↦ (fderiv ℝ (fun w ↦ (ψ w).toReal) xk) (z - xk))
        (fderiv ℝ (fun w ↦ (ψ w).toReal) xk) xNext := by
      have heq : (fun z ↦ (fderiv ℝ (fun w ↦ (ψ w).toReal) xk) (z - xk)) =
          fun z ↦ (fderiv ℝ (fun w ↦ (ψ w).toReal) xk) z -
            (fderiv ℝ (fun w ↦ (ψ w).toReal) xk) xk := by
        ext z; rw [map_sub]
      rw [heq]; exact (fderiv ℝ (fun w ↦ (ψ w).toReal) xk).hasFDerivAt.sub_const _
    have hbreg_eq : breg =
        fun z ↦ ((ψ z).toReal - (ψ xk).toReal) -
          (fderiv ℝ (fun w ↦ (ψ w).toReal) xk) (z - xk) := by
      ext z; simp only [breg, Optimization.erealBregmanDiv_def, bregmanDivergence_def]
    rw [hbreg_eq]
    exact h1.sub h2
  have hline : Tendsto (fun t : ℝ ↦ (breg (xNext + t • (u - xNext)) - breg xNext) / t)
      (𝓝[>] 0) (𝓝 ((fderiv ℝ (fun z ↦ (ψ z).toReal) xNext -
        fderiv ℝ (fun z ↦ (ψ z).toReal) xk) (u - xNext))) := by
    have hline_f : HasFDerivAt (fun t : ℝ ↦ xNext + t • (u - xNext))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (u - xNext)) (0 : ℝ) := by
      simpa using ((hasFDerivAt_id (0 : ℝ)).smul_const (u - xNext)).const_add xNext
    have hbreg_at : HasFDerivAt breg
        (fderiv ℝ (fun z ↦ (ψ z).toReal) xNext - fderiv ℝ (fun z ↦ (ψ z).toReal) xk)
        (xNext + (0 : ℝ) • (u - xNext)) := by
      simpa only [zero_smul, add_zero] using hbreg_deriv
    have hcomp_deriv := hbreg_at.comp (0 : ℝ) hline_f
    have hcomp := hcomp_deriv.hasDerivAt
    have hcomp_val : ((fderiv ℝ (fun z ↦ (ψ z).toReal) xNext -
          fderiv ℝ (fun z ↦ (ψ z).toReal) xk).comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (u - xNext))) 1 =
        (fderiv ℝ (fun z ↦ (ψ z).toReal) xNext -
          fderiv ℝ (fun z ↦ (ψ z).toReal) xk) (u - xNext) := by
      simp
    rw [hcomp_val] at hcomp
    simpa [Function.comp_def, slope_def_field, zero_add, div_eq_inv_mul] using
      hcomp.tendsto_slope_zero_right
  have htend : Tendsto (fun t : ℝ ↦
      γ * g (u - xNext) + γ * ((h u).toReal - (h xNext).toReal) +
        (breg (xNext + t • (u - xNext)) - breg xNext) / t)
      (𝓝[>] 0)
      (𝓝 (γ * g (u - xNext) + γ * ((h u).toReal - (h xNext).toReal) +
        (fderiv ℝ (fun z ↦ (ψ z).toReal) xNext -
          fderiv ℝ (fun z ↦ (ψ z).toReal) xk) (u - xNext))) :=
    tendsto_const_nhds.add hline
  have hstep' : Set.Ioo (0 : ℝ) 1 ⊆
      {t : ℝ | 0 ≤ γ * g (u - xNext) + γ * ((h u).toReal - (h xNext).toReal) +
        (breg (xNext + t • (u - xNext)) - breg xNext) / t} := fun t ht ↦ hstep t ht
  have hlim := ge_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hstep')
  rw [show fderiv ℝ (fun z ↦ (ψ z).toReal) xk - fderiv ℝ (fun z ↦ (ψ z).toReal) xNext =
      -(fderiv ℝ (fun z ↦ (ψ z).toReal) xNext - fderiv ℝ (fun z ↦ (ψ z).toReal) xk) by abel,
    neg_apply]
  linarith
where
  hdxNext_sub (xk : E) {xNext : E} (hdiff : DifferentiableAt ℝ (fun z ↦ (ψ z).toReal) xNext) :
      HasFDerivAt (fun z ↦ (ψ z).toReal - (ψ xk).toReal)
        (fderiv ℝ (fun z ↦ (ψ z).toReal) xNext) xNext :=
    hdiff.hasFDerivAt.sub_const _

/-- One-step composite Bregman decrease inequality combining `compositeStep_variational_ineq`,
the three-point Bregman identity, strong convexity of `ψ`, and Fenchel–Young. -/
theorem compositeStep_decrease [FiniteDimensional ℝ E] {ψ f h : E → EReal}
    {σ M_f γk : ℝ} {dfk : StrongDual ℝ E} {xk xk1 xStar : E}
    (hσ : 0 < σ) (hψ : IsProperClosedConvex ψ)
    (hψ_diff : ∀ z ∈ subdiffDom ψ,
      z ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun w ↦ (ψ w).toReal) z)
    (hψ_sc : StrongConvexOn (compositeDom h ψ) σ (fun z ↦ (ψ z).toReal))
    (hA : IsCompositeAssumption f h M_f) (hγk : 0 < γk)
    (hxk : xk ∈ compositeDom h ψ) (hxk1 : xk1 ∈ compositeDom h ψ)
    (hxStar : xStar ∈ compositeDom h ψ) (hdfk : dfk ∈ normedSubdiff f xk)
    (hmink : IsMinOn (compositeStepObj ψ h γk dfk xk) (compositeDom h ψ) xk1) :
    γk * ((f xk).toReal + (h xk1).toReal - compositeObj f h xStar) ≤
      (Optimization.erealBregmanDiv ψ xStar xk - Optimization.erealBregmanDiv ψ xStar xk1) +
        γk ^ 2 / (2 * σ) * ‖dfk‖ ^ 2 := by
  have hxStar_eff_f : xStar ∈ effDom f := interior_subset (hA.dom_subset hxStar.1)
  have hvar := compositeStep_variational_ineq hψ hψ_diff hA.hh hγk dfk hxk1 hxStar hmink
  have h3pt :
      (fderiv ℝ (fun z ↦ (ψ z).toReal) xk - fderiv ℝ (fun z ↦ (ψ z).toReal) xk1) (xStar - xk1) =
        Optimization.erealBregmanDiv ψ xStar xk1 + Optimization.erealBregmanDiv ψ xk1 xk -
          Optimization.erealBregmanDiv ψ xStar xk := by
    rw [Optimization.erealBregmanDiv_def, Optimization.erealBregmanDiv_def,
      Optimization.erealBregmanDiv_def]
    exact bregman_three_points_identity (fun z ↦ (ψ z).toReal) xk1 xk xStar
  have hbreg_sc : (σ / 2) * ‖xk - xk1‖ ^ 2 ≤ Optimization.erealBregmanDiv ψ xk1 xk := by
    rw [Optimization.erealBregmanDiv_def]
    exact bregmanDivergence_ge_half_sigma_norm_sq hψ_sc hxk1 hxk (hψ_diff xk hxk.2).2
  have hfy : (γk • dfk) (xk - xk1) ≤ (σ / 2) * ‖xk - xk1‖ ^ 2 + ‖γk • dfk‖ ^ 2 / (2 * σ) := by
    have h1 := fenchel_young_ineq (xk - xk1) (γk • dfk) (inv_pos.mpr hσ)
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have heq_a : ‖xk - xk1‖ ^ 2 / (2 * σ⁻¹) = σ / 2 * ‖xk - xk1‖ ^ 2 := by field_simp
    have heq_b : σ⁻¹ * ‖γk • dfk‖ ^ 2 / 2 = ‖γk • dfk‖ ^ 2 / (2 * σ) := by field_simp
    linarith [heq_a, heq_b]
  simp only [smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hγk.le, mul_pow] at hfy
  have hf_sub : (f xk).toReal - (f xStar).toReal ≤ dfk (xk - xStar) := by
    have hle := toReal_add_le_toReal_of_mem_normedSubdiff hdfk hxStar_eff_f.2
    rw [show xStar - xk = -(xk - xStar) by abel, map_neg] at hle
    linarith
  have hmul_sub := mul_le_mul_of_nonneg_left hf_sub hγk.le
  have hsplit : γk * dfk (xk - xStar) = γk * dfk (xk1 - xStar) + γk * dfk (xk - xk1) := by
    have hvec : xk - xStar = (xk1 - xStar) + (xk - xk1) := by abel
    rw [hvec, map_add]; ring
  have hneg1 : dfk (xStar - xk1) = -dfk (xk1 - xStar) := by
    rw [show xStar - xk1 = -(xk1 - xStar) by abel, map_neg]
  rw [h3pt] at hvar
  rw [hneg1] at hvar
  have hdiv : γk ^ 2 * ‖dfk‖ ^ 2 / (2 * σ) = γk ^ 2 / (2 * σ) * ‖dfk‖ ^ 2 := by ring
  rw [compositeObj_apply]
  linarith

/-- Convexity of `compositeObj f h` on `compositeDom h ψ`. -/
theorem convexOn_compositeObj [FiniteDimensional ℝ E] {ψ f h : E → EReal} {M_f : ℝ}
    (hψ : IsProperClosedConvex ψ)
    (hψ_diff : ∀ z ∈ subdiffDom ψ,
      z ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun w ↦ (ψ w).toReal) z)
    (hA : IsCompositeAssumption f h M_f) :
    ConvexOn ℝ (compositeDom h ψ) (compositeObj f h) := by
  have hQ_conv := convex_compositeDom hA.hh hψ hψ_diff
  have hf_conv : ConvexOn ℝ (compositeDom h ψ) (fun z ↦ (f z).toReal) :=
    hA.hf.convexOn_toReal.subset (fun z hz ↦ interior_subset (hA.dom_subset hz.1)) hQ_conv
  have hh_conv : ConvexOn ℝ (compositeDom h ψ) (fun z ↦ (h z).toReal) :=
    hA.hh.convexOn_toReal.subset (fun z hz ↦ hz.1) hQ_conv
  exact hf_conv.add hh_conv

/-- **Main convergence inequality for composite mirror descent**:
under `IsCompositeAssumption f h M_f`, `h ≥ 0` on `effDom h`, `ψ` proper closed convex and
differentiable on `subdiffDom ψ`, `StrongConvexOn (compositeDom h ψ) σ (fun z ↦ (ψ z).toReal)`
(`0 < σ`), positive non-increasing step sizes `{γ_k}` on `1..N`, `-1 ≤ m ≤ 0`, optimal
`xStar ∈ compositeDom h ψ`, and `V_ψ(xStar, z) ≤ V_ψ(xStar, x 1)` for all `z ∈ compositeDom h ψ`,
the weighted ergodic average `compositeMirrorAvg γ m N x` lies in `compositeDom h ψ` and satisfies
the general power-weighted rate bound. -/
theorem theo_main_ineq_mirrorC [FiniteDimensional ℝ E] {ψ f h : E → EReal}
    {σ M_f m : ℝ} {N : ℕ} {γ : ℕ → ℝ} {df : ℕ → StrongDual ℝ E} {x : ℕ → E} {xStar : E}
    (hN : 1 ≤ N) (hσ : 0 < σ) (hm_lo : -1 ≤ m) (hm_hi : m ≤ 0)
    (hψ : IsProperClosedConvex ψ)
    (hψ_diff : ∀ z ∈ subdiffDom ψ,
      z ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun w ↦ (ψ w).toReal) z)
    (hψ_sc : StrongConvexOn (compositeDom h ψ) σ (fun z ↦ (ψ z).toReal))
    (hA : IsCompositeAssumption f h M_f)
    (hh_nonneg : ∀ z ∈ effDom h, 0 ≤ (h z).toReal)
    (hrun : IsMirrorCDescentRun ψ f h γ df x N)
    (hγ_pos : ∀ k ∈ Finset.Icc 1 N, 0 < γ k)
    (hγ_anti : ∀ k₁ ∈ Finset.Icc 1 N, ∀ k₂ ∈ Finset.Icc 1 N, k₁ ≤ k₂ → γ k₂ ≤ γ k₁)
    (hxStar : xStar ∈ compositeDom h ψ)
    (hxStar_min : IsMinOn (compositeObj f h) (compositeDom h ψ) xStar)
    (hcond : ∀ z ∈ compositeDom h ψ,
      Optimization.erealBregmanDiv ψ xStar z ≤ Optimization.erealBregmanDiv ψ xStar (x 1)) :
    compositeMirrorAvg γ m N x ∈ compositeDom h ψ ∧
      0 ≤ compositeObj f h (compositeMirrorAvg γ m N x) - compositeObj f h xStar ∧
      compositeObj f h (compositeMirrorAvg γ m N x) - compositeObj f h xStar ≤
        (∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m))⁻¹ *
          ((h (x 1)).toReal / (γ 1) ^ m +
            Optimization.erealBregmanDiv ψ xStar (x 1) / (γ N) ^ (m + 1) +
            (2 * σ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, ‖df k‖ ^ 2 / (γ k) ^ (m - 1)) := by
  set Q := compositeDom h ψ
  set s : Finset ℕ := Finset.Icc 1 N
  have hQ_conv : Convex ℝ Q := convex_compositeDom hA.hh hψ hψ_diff
  have hx_mem : ∀ k ∈ s, x k ∈ Q := fun k hk ↦ (hrun.2 k hk).1
  have hxhat_mem : compositeMirrorAvg γ m N x ∈ Q :=
    compositeMirrorAvg_mem hQ_conv m hN hγ_pos hx_mem
  have hlow : 0 ≤ compositeObj f h (compositeMirrorAvg γ m N x) - compositeObj f h xStar :=
    sub_nonneg.mpr (hxStar_min hxhat_mem)
  have hV_nonneg : ∀ z ∈ Q, ∀ w ∈ Q, 0 ≤ Optimization.erealBregmanDiv ψ z w := fun z hz w hw ↦ by
    rw [Optimization.erealBregmanDiv_def]
    exact (bregmanDivergence_ge_half_sigma_norm_sq hψ_sc hz hw (hψ_diff w hw.2).2).trans'
      (by positivity)
  let V : ℕ → ℝ := fun k ↦ Optimization.erealBregmanDiv ψ xStar (x k)
  let H : ℕ → ℝ := fun k ↦ (h (x k)).toReal
  have hk_step : ∀ k ∈ s,
      (f (x k)).toReal + H (k + 1) - compositeObj f h xStar ≤
        (V k - V (k + 1)) / γ k + γ k * ‖df k‖ ^ 2 / (2 * σ) := fun k hk ↦ by
    obtain ⟨hxk, hxk1, hdfk, hmink⟩ := hrun.2 k hk
    have hγk := hγ_pos k hk
    have hdec := compositeStep_decrease hσ hψ hψ_diff hψ_sc hA hγk hxk hxk1 hxStar hdfk hmink
    have hdiv := div_le_div_of_nonneg_right hdec hγk.le
    have hγ_ne : γ k ≠ 0 := hγk.ne'
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hlhs : γ k * ((f (x k)).toReal + (h (x (k + 1))).toReal - compositeObj f h xStar) / γ k =
        (f (x k)).toReal + H (k + 1) - compositeObj f h xStar := by dsimp only [H]; field_simp
    have hrhs : (V k - V (k + 1) + (γ k) ^ 2 / (2 * σ) * ‖df k‖ ^ 2) / γ k =
        (V k - V (k + 1)) / γ k + γ k * ‖df k‖ ^ 2 / (2 * σ) := by field_simp
    rwa [hlhs, hrhs] at hdiv
  have hweighted_step : ∀ k ∈ s,
      (γ k) ^ (-m) * ((f (x k)).toReal + H (k + 1) - compositeObj f h xStar) ≤
        (γ k) ^ (-(m + 1)) * (V k - V (k + 1)) +
          (2 * σ)⁻¹ * (‖df k‖ ^ 2 / (γ k) ^ (m - 1)) := fun k hk ↦ by
    have hγk := hγ_pos k hk
    have hmul := mul_le_mul_of_nonneg_left (hk_step k hk) (Real.rpow_nonneg hγk.le (-m))
    have h1 : (γ k) ^ (-m) * ((V k - V (k + 1)) / γ k) =
        (γ k) ^ (-(m + 1)) * (V k - V (k + 1)) := by
      rw [show (V k - V (k + 1)) / γ k = (γ k) ^ (-1 : ℝ) * (V k - V (k + 1)) by
        rw [Real.rpow_neg_one, div_eq_inv_mul], ← mul_assoc, ← Real.rpow_add hγk]
      congr 2; ring
    have h2 : (γ k) ^ (-m) * (γ k * ‖df k‖ ^ 2 / (2 * σ)) =
        (2 * σ)⁻¹ * (‖df k‖ ^ 2 / (γ k) ^ (m - 1)) := by
      have hpow : (γ k) ^ (-m) * γ k = ((γ k) ^ (m - 1))⁻¹ := by
        conv_lhs => rhs; rw [← Real.rpow_one (γ k)]
        rw [← Real.rpow_add hγk, ← Real.rpow_neg hγk.le]; congr 1; ring
      calc
        (γ k) ^ (-m) * (γ k * ‖df k‖ ^ 2 / (2 * σ))
            = (2 * σ)⁻¹ * (‖df k‖ ^ 2 * ((γ k) ^ (-m) * γ k)) := by ring
        _ = (2 * σ)⁻¹ * (‖df k‖ ^ 2 / (γ k) ^ (m - 1)) := by rw [hpow, div_eq_mul_inv]
    rw [mul_add, h1, h2] at hmul; exact hmul
  have hsum_step :
      ∑ k ∈ s, (γ k) ^ (-m) * ((f (x k)).toReal + H (k + 1) - compositeObj f h xStar) ≤
        V 1 / (γ N) ^ (m + 1) + (2 * σ)⁻¹ * ∑ k ∈ s, ‖df k‖ ^ 2 / (γ k) ^ (m - 1) := by
    have hsum1 := Finset.sum_le_sum hweighted_step
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
    have hxN1 : x (N + 1) ∈ Q := (hrun.2 N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)).2.1
    have htel := weighted_bregman_telescope_le hN hγ_pos hγ_anti hm_lo
      (hV_nonneg xStar hxStar (x (N + 1)) hxN1) (fun k hk ↦ hcond (x k) (hx_mem k hk))
    rw [Real.rpow_neg (hγ_pos N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)).le, inv_mul_eq_div] at htel
    linarith
  have hH_nonneg : ∀ k ∈ Finset.Icc 2 (N + 1), 0 ≤ H k := fun k hk ↦ by
    have hk' := Finset.mem_Icc.mp hk
    have hxk : x k ∈ Q := by
      have hstep := (hrun.2 (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.1
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hstep
    exact hh_nonneg (x k) hxk.1
  have hshift := weighted_composite_shift_le hN hγ_pos hγ_anti hm_hi hH_nonneg
  have hsum_F : ∑ k ∈ s, (γ k) ^ (-m) * (compositeObj f h (x k) - compositeObj f h xStar) ≤
      (γ 1) ^ (-m) * H 1 +
        ∑ k ∈ s, (γ k) ^ (-m) * ((f (x k)).toReal + H (k + 1) - compositeObj f h xStar) := by
    have heq1 : ∑ k ∈ s, (γ k) ^ (-m) * (compositeObj f h (x k) - compositeObj f h xStar) =
        (∑ k ∈ s, (γ k) ^ (-m) * ((f (x k)).toReal - compositeObj f h xStar)) +
          ∑ k ∈ s, (γ k) ^ (-m) * H k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [compositeObj_apply]; dsimp only [H]; ring
    have heq2 : ∑ k ∈ s, (γ k) ^ (-m) * ((f (x k)).toReal + H (k + 1) - compositeObj f h xStar) =
        (∑ k ∈ s, (γ k) ^ (-m) * ((f (x k)).toReal - compositeObj f h xStar)) +
          ∑ k ∈ s, (γ k) ^ (-m) * H (k + 1) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hsum_w_pos : 0 < ∑ k ∈ s, (γ k) ^ (-m) :=
    Finset.sum_pos (fun k hk ↦ Real.rpow_pos_of_pos (hγ_pos k hk) (-m))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  have hj := convexOn_weightedAvg_le_of_pos (convexOn_compositeObj hψ hψ_diff hA)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ (fun k hk ↦ Real.rpow_pos_of_pos (hγ_pos k hk) (-m))
    hx_mem xStar
  have hγ1_div : (γ 1) ^ (-m) * H 1 = (h (x 1)).toReal / (γ 1) ^ m := by
    rw [Real.rpow_neg (hγ_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)).le, div_eq_mul_inv, mul_comm]
  have hcomb : (∑ k ∈ s, (γ k) ^ (-m)) *
      (compositeObj f h (compositeMirrorAvg γ m N x) - compositeObj f h xStar) ≤
      (h (x 1)).toReal / (γ 1) ^ m + V 1 / (γ N) ^ (m + 1) +
        (2 * σ)⁻¹ * ∑ k ∈ s, ‖df k‖ ^ 2 / (γ k) ^ (m - 1) := by
    dsimp only [compositeMirrorAvg]; linarith
  refine ⟨hxhat_mem, hlow, ?_⟩
  have hfin := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hsum_w_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hsum_w_pos.ne', one_mul] at hfin

/-- Constructive packaging of `theo_main_ineq_mirrorC` on `mirrorCDescentRun`. -/
theorem theo_main_ineq_mirrorC_constructive [FiniteDimensional ℝ E] {ψ f h : E → EReal}
    {σ M_f m : ℝ} {N : ℕ} {γ : ℕ → ℝ} {x1 xStar : E}
    (hN : 1 ≤ N) (hσ : 0 < σ) (hm_lo : -1 ≤ m) (hm_hi : m ≤ 0)
    (hψ : IsProperClosedConvex ψ)
    (hψ_diff : ∀ z ∈ subdiffDom ψ,
      z ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun w ↦ (ψ w).toReal) z)
    (hψ_sc : StrongConvexOn (effDom h ∩ effDom ψ) σ (fun z ↦ (ψ z).toReal))
    (hA : IsCompositeAssumption f h M_f)
    (hsub : subdiffDom h ⊆ subdiffDom ψ)
    (hh_nonneg : ∀ z ∈ effDom h, 0 ≤ (h z).toReal)
    (hγ_pos : ∀ k ∈ Finset.Icc 1 N, 0 < γ k)
    (hγ_anti : ∀ k₁ ∈ Finset.Icc 1 N, ∀ k₂ ∈ Finset.Icc 1 N, k₁ ≤ k₂ → γ k₂ ≤ γ k₁)
    (hx1 : x1 ∈ compositeDom h ψ) (hxStar : xStar ∈ compositeDom h ψ)
    (hxStar_min : IsMinOn (compositeObj f h) (compositeDom h ψ) xStar)
    (hcond : ∀ z ∈ compositeDom h ψ,
      Optimization.erealBregmanDiv ψ xStar z ≤ Optimization.erealBregmanDiv ψ xStar x1) :
    compositeMirrorAvg γ m N (mirrorCDescentRun ψ f h γ x1) ∈ compositeDom h ψ ∧
      0 ≤ compositeObj f h (compositeMirrorAvg γ m N (mirrorCDescentRun ψ f h γ x1)) -
          compositeObj f h xStar ∧
      compositeObj f h (compositeMirrorAvg γ m N (mirrorCDescentRun ψ f h γ x1)) -
          compositeObj f h xStar ≤
        (∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m))⁻¹ *
          ((h x1).toReal / (γ 1) ^ m +
            Optimization.erealBregmanDiv ψ xStar x1 / (γ N) ^ (m + 1) +
            (2 * σ)⁻¹ * ∑ k ∈ Finset.Icc 1 N,
              ‖chooseErealSubgrad f (mirrorCDescentRun ψ f h γ x1 k)‖ ^ 2 / (γ k) ^ (m - 1)) := by
  have hrun := mirrorCDescentRun_isMirrorCDescentRun γ N hψ hψ_diff hA hsub hσ hψ_sc hγ_pos hx1
  have hQ_sc := strongConvexOn_compositeDom hA.hh hψ hψ_diff hψ_sc
  simpa only [mirrorCDescentRun_one] using
    theo_main_ineq_mirrorC hN hσ hm_lo hm_hi hψ hψ_diff hQ_sc hA hh_nonneg hrun hγ_pos hγ_anti
      hxStar hxStar_min (by simpa only [mirrorCDescentRun_one] using hcond)

end Setup

end CompositeModelAndAlgorithm

end Papers.arxiv_2401_04754

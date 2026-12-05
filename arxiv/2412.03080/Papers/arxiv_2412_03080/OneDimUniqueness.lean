module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Papers.arxiv_2412_03080.OneDimCircle
public import Papers.arxiv_2412_03080.OneDimHyperbolicLine

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Sequences

/-!
# One-Dimensional Mass Center Systems on $\mathbb{S}^1$, $\mathbb{H}^1$, and $\mathbb{E}^1$

Umbrella summary and Euclidean 1D uniqueness results completing the one-dimensional analysis:
positive-mass continuity and zero-mass ambient-cone failure for `oneDimDeformedEvalEuclidean k`
($k \neq 0$), uniqueness of `MassCenterSystem .euclidean 1` (paired with `OneDimCircle` for
$\mathbb{S}^1$ and `OneDimHyperbolicLine` for uncountably many systems on $\mathbb{H}^1$), and
the trigonometric counterpart $\mathcal{F}_k^s$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.oneDimDeformedEvalEuclidean_zero`,
  `Papers.arxiv_2412_03080.continuous_oneDimDeformedEvalEuclidean_of_ne_zero`,
  `Papers.arxiv_2412_03080.oneDimDeformedEvalEuclidean_axioms_and_injOn`,
  `Papers.arxiv_2412_03080.not_continuous_oneDimDeformedEvalEuclidean_of_ne_zero`:
  axioms on positive-mass curves and zero-mass ambient-cone discontinuity of $\mathcal{F}_k$ on
  $\mathbb{E}^1$ ($k \neq 0$).
* `Papers.arxiv_2412_03080.MassCenterSystem.op_eq_add_euclidean_one`,
  `Papers.arxiv_2412_03080.MassCenterSystem.eq_canonicalMassCenterSystem_euclidean_one`,
  `Papers.arxiv_2412_03080.instUniqueMassCenterSystemEuclideanOne`,
  `Papers.arxiv_2412_03080.not_exists_distinct_massCenterSystem_euclidean_one`,
  `Papers.arxiv_2412_03080.nonempty_massCenterSystem_euclidean_one`:
  existence and uniqueness of `MassCenterSystem .euclidean 1` under the ambient-cone continuity
  axiom.
* `Papers.arxiv_2412_03080.oneDimTrigEvalEuclidean`,
  `Papers.arxiv_2412_03080.oneDimTrigEvalEuclidean_def`,
  `Papers.arxiv_2412_03080.oneDimTrigEvalEuclidean_reflection_and_single_point_counterexample`,
  `Papers.arxiv_2412_03080.not_translation_invariant_oneDimTrigEvalEuclidean`,
  `Papers.arxiv_2412_03080.not_isometry_invariant_oneDimTrigEvalEuclidean`:
  the trigonometric counterpart $\mathcal{F}_k^s$ ($k > 0$), reflection invariance, and failure of
  single-point and translation invariance at $x = \pi / k$.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsection
  3.5 (`\label{s1}`, lines 901–1124, Figure `circle1.tex`).

## Formalization Notes

* In Subsection 3.5.2 (`Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, lines 1085–1121), the
  displayed formula for $\mathfrak{M}_k$ on line 1090 writes $2 \sum_{i \neq j} m_i m_j
  \cosh k(x_i - x_j)$ for unordered distinct pairs $\{i, j\}$ ($i < j$), matching line 1101's
  identity $\mathfrak{M}_k^2 = (\sum m_i \cosh(k x_i))^2 - (\sum m_i \sinh(k x_i))^2$.
  Furthermore, under the ambient $\mathbb{R}^2$ subspace topology on $\mathbb{R}^+ \mathbb{X}^1$
  specified in the Axiom of Continuity (line 438), $\mathcal{F}_k$ is continuous on all nonzero
  material-vector curves for every $k \in [0, \infty)$ in both $\mathbb{E}^1$ and $\mathbb{H}^1$,
  and extends continuously to $\mathbf{0} \in \mathbb{R}^+ \mathbb{H}^1$ precisely for
  $k \in [0, 1]$ (yielding uncountably many `MassCenterSystem .hyperbolic 1`), whereas at
  $\mathbf{0} \in \mathbb{R}^+ \mathbb{E}^1$ the curve $t \mapsto (\max(t, 0), \max(t, 0)^3)$
  converges to $\mathbf{0}$ in $\mathbb{R}^2$ while $\mathcal{F}_k$ diverges for every $k \neq 0$
  (forcing `Unique (MassCenterSystem .euclidean 1)` under full ambient-cone continuity, while
  preserving uncountability on positive-mass curves). Similarly, in line 1121, $\mathcal{F}_k^s$
  is invariant under reflections $x \mapsto -x$ and violates single-point at $x = \pi / k$, which
  also breaks translation invariance by $p = \pi / k$.
-/

public section
noncomputable section

open Filter Function Matrix Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_03080

/-! ### 1. Deformed Operations $\mathcal{F}_k$ on $\mathbb{E}^1$: Continuity and Failure at Zero -/

@[simp, grind =] theorem oneDimDeformedEvalEuclidean_zero {N : ℕ}
    (a : Fin N → MaterialVec .euclidean 1) : oneDimDeformedEvalEuclidean 0 a = ∑ i, a i := by
  rw [oneDimDeformedEvalEuclidean_eq_symm_hyp, eucToHyp_eval_zero, Equiv.symm_apply_apply]
  congr 1; funext i; exact Equiv.symm_apply_apply eucToHyp (a i)

theorem continuous_oneDimDeformedEvalEuclidean_of_ne_zero (k : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {T : Type*} [TopologicalSpace T] {a : Fin N → T → MaterialVec .euclidean 1}
    (hcont : ∀ i, Continuous (a i)) (hne : ∀ i t, a i t ≠ 0) :
    Continuous (fun t ↦ oneDimDeformedEvalEuclidean k (fun i ↦ a i t)) := by
  rw [show (fun t ↦ oneDimDeformedEvalEuclidean k (fun i ↦ a i t)) =
      fun t ↦ eucToHyp.symm (oneDimDeformedEvalHyperbolic k (fun i ↦ eucToHyp (a i t))) from
    funext fun t ↦ oneDimDeformedEvalEuclidean_eq_symm_hyp k _]
  refine continuous_eucToHyp_symm.comp
    (continuous_oneDimDeformedEvalHyperbolic_of_ne_zero k hN (fun i ↦ ?_) fun i t ↦ ?_)
  · exact continuous_iff_continuousAt.mpr fun t ↦
      (continuousOn_eucToHyp.continuousAt (isOpen_compl_singleton.mem_nhds (hne i t))).comp
        (hcont i).continuousAt
  · exact (MaterialVec.mass_pos_iff _).mp
      (by rw [mass_eucToHyp]; exact (a i t).mass_pos_iff.mpr (hne i t))

/-- All mass center axioms other than zero-mass continuity hold for `oneDimDeformedEvalEuclidean k`
for every $k \in \mathbb{R}$, and distinct $k_1, k_2 \in [0, \infty)$ give distinct operations. -/
theorem oneDimDeformedEvalEuclidean_axioms_and_injOn (k : ℝ) :
    (∀ f : Fin 1 → MaterialVec .euclidean 1, oneDimDeformedEvalEuclidean k f = f 0) ∧
    (∀ (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (a : MaterialVec .euclidean 1),
      oneDimDeformedEvalEuclidean k
        ![MaterialVec.scaleNonneg r₁ hr₁ a, MaterialVec.scaleNonneg r₂ hr₂ a] =
        MaterialVec.scaleNonneg (r₁ + r₂) (add_nonneg hr₁ hr₂) a) ∧
    (∀ {N m : ℕ} (_hm1 : 1 ≤ m) (hmN : m < N) (σ : Equiv.Perm (Fin N))
      (a : Fin N → MaterialVec .euclidean 1),
      oneDimDeformedEvalEuclidean k
        ![oneDimDeformedEvalEuclidean k (fun i : Fin m ↦ a (σ (Fin.castLE hmN.le i))),
          oneDimDeformedEvalEuclidean k (fun j : Fin (N - m) ↦ a (σ ⟨m + j.1, by omega⟩))] =
        oneDimDeformedEvalEuclidean k a) ∧
    (∀ {N : ℕ} (g : ModelSpace .euclidean 1 ≃ᵢ ModelSpace .euclidean 1)
      (a : Fin N → MaterialVec .euclidean 1),
      oneDimDeformedEvalEuclidean k (fun i ↦ MaterialVec.mapIsometry g (a i)) =
        MaterialVec.mapIsometry g (oneDimDeformedEvalEuclidean k a)) ∧
    (∀ {k₂ : ℝ}, 0 ≤ k → 0 ≤ k₂ →
      (∀ a : Fin 2 → MaterialVec .euclidean 1,
        oneDimDeformedEvalEuclidean k a = oneDimDeformedEvalEuclidean k₂ a) → k = k₂) := by
  refine ⟨fun f ↦ ?_, fun r₁ r₂ hr₁ hr₂ a ↦ ?_, fun {N m} _ hmN σ a ↦ ?_, fun {N} g a ↦ ?_,
    fun {k₂} hk₁ hk₂ heq ↦ ?_⟩
  · simp [oneDimDeformedEvalEuclidean_eq_symm_hyp, oneDimDeformedEvalHyperbolic_single_point]
  · simp only [oneDimDeformedEvalEuclidean_eq_symm_hyp]
    rw [show (fun i : Fin 2 ↦ eucToHyp
        (![MaterialVec.scaleNonneg r₁ hr₁ a, MaterialVec.scaleNonneg r₂ hr₂ a] i)) =
        ![MaterialVec.scaleNonneg r₁ hr₁ (eucToHyp a),
          MaterialVec.scaleNonneg r₂ hr₂ (eucToHyp a)] by
        ext i; fin_cases i <;> simp [eucToHyp_scaleNonneg],
      oneDimDeformedEvalHyperbolic_overlapping]
    exact eucToHyp.injective (by simp [eucToHyp_scaleNonneg])
  · simp only [oneDimDeformedEvalEuclidean_eq_symm_hyp]
    rw [show (fun i : Fin 2 ↦ eucToHyp (![eucToHyp.symm (oneDimDeformedEvalHyperbolic k
          (fun j : Fin m ↦ eucToHyp (a (σ (Fin.castLE hmN.le j))))),
        eucToHyp.symm (oneDimDeformedEvalHyperbolic k
          (fun j : Fin (N - m) ↦ eucToHyp (a (σ ⟨m + j.1, by omega⟩))))] i)) =
        ![oneDimDeformedEvalHyperbolic k (fun j : Fin m ↦ eucToHyp (a (σ (Fin.castLE hmN.le j)))),
          oneDimDeformedEvalHyperbolic k
            (fun j : Fin (N - m) ↦ eucToHyp (a (σ ⟨m + j.1, by omega⟩)))] by
      ext i; fin_cases i <;> simp,
      oneDimDeformedEvalHyperbolic_perm_partition k hmN σ (fun i ↦ eucToHyp (a i))]
  · let gH : ModelSpace .hyperbolic 1 ≃ᵢ ModelSpace .hyperbolic 1 :=
      hyperbolicOneCoordEquiv.trans ((euclideanOneCoordEquiv.symm.trans
        (g.trans euclideanOneCoordEquiv)).trans hyperbolicOneCoordEquiv.symm)
    have hcomm : ∀ u : MaterialVec .euclidean 1,
        eucToHyp (MaterialVec.mapIsometry g u) =
          MaterialVec.mapIsometry gH (eucToHyp u) := fun u ↦ by
      by_cases hu : u = 0; · simp [hu, eucToHyp_zero]
      have hu_pt : u.toModelSpace hu = euclideanOneCoordEquiv.symm (u.pointVec 0) :=
        ModelSpace.ext <| ambient_one_ext (by simp [MaterialVec.val_toModelSpace])
          (by
            change (u.toModelSpace hu).val (Fin.last 1) =
              (euclideanOneCoordEquiv.symm (u.pointVec 0)).val 1
            rw [val_euclideanOneCoordEquiv_symm_one]
            exact (u.toModelSpace hu).last_val_euclidean)
      apply MaterialVec.ext
      rw [eucToHyp_apply, eucToHyp_apply, MaterialVec.mapIsometry_ofMassPoint,
        MaterialVec.vec_ofMassPoint, MaterialVec.vec_ofMassPoint, MaterialVec.mass_mapIsometry,
        MaterialVec.pointVec_mapIsometry g hu, hu_pt, ← euclideanOneCoordEquiv_apply]
      congr 2; exact hyperbolicOneCoordEquiv.injective (by simp [gH])
    simp only [oneDimDeformedEvalEuclidean_eq_symm_hyp]
    rw [show (fun i ↦ eucToHyp (MaterialVec.mapIsometry g (a i))) =
      fun i ↦ MaterialVec.mapIsometry gH (eucToHyp (a i)) from funext fun i ↦ hcomm (a i),
      oneDimDeformedEvalHyperbolic_isometry_invariant]
    exact eucToHyp.injective (by simp [hcomm])
  · exact oneDimDeformedEval_injOn_Ici_hyp hk₁ hk₂ fun a ↦ eucToHyp.symm.injective (by
      simpa [oneDimDeformedEvalEuclidean_eq_symm_hyp] using
        congrArg eucToHyp (heq fun i ↦ eucToHyp.symm (a i)))

/-- For $k \neq 0$, `oneDimDeformedEvalEuclidean k` fails zero-mass continuity in
$\mathbb{R}^2$. -/
theorem not_continuous_oneDimDeformedEvalEuclidean_of_ne_zero {k : ℝ} (hk : k ≠ 0) :
    ∃ a b : ℝ → MaterialVec .euclidean 1, Continuous a ∧ Continuous b ∧
      ¬ Continuous (fun t ↦ oneDimDeformedEvalEuclidean k ![a t, b t]) := by
  let a : ℝ → MaterialVec .euclidean 1 := fun t ↦
    ⟨WithLp.toLp 2 ![max t 0, max t 0 ^ 3], mem_materialCone_euclidean_iff.mpr
      ⟨by change 0 ≤ max t 0 ^ 3; positivity, fun h0 ↦ by
        have hm0 : max t 0 = 0 := by by_contra hne; exact absurd h0 (pow_ne_zero 3 hne)
        exact ambient_one_ext (by simp [hm0]) (by simp [hm0])⟩⟩
  let b : ℝ → MaterialVec .euclidean 1 := fun _ ↦
    MaterialVec.ofMassPoint 1 zero_le_one (euclideanOneCoordEquiv.symm 0)
  have ha_cont : Continuous a := by
    rw [(MaterialVec.isInducing_vec .euclidean 1).continuous_iff]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    fin_cases j; · exact continuous_id.max continuous_const
    · exact (continuous_id.max continuous_const).pow 3
  have ha0 : a 0 = 0 := MaterialVec.ext (ambient_one_ext (by simp [a]) (by simp [a]))
  refine ⟨a, b, ha_cont, continuous_const, fun hcont ↦ mass_at_zero_contra hcont (by
    have hop : oneDimDeformedEvalEuclidean k ![0, b 0] = b 0 := by
      simpa using (oneDimDeformedEvalEuclidean_axioms_and_injOn k).2.1 0 1 le_rfl zero_le_one (b 0)
    simp [ha0, hop, b]) fun r hr ↦ ?_⟩
  set t₁ := min (r / 2) (k ^ 2 / 16); have ht₁ : 0 < t₁ := lt_min (by positivity) (by positivity)
  refine ⟨t₁, ht₁, (min_le_left _ _).trans_lt (by linarith), ?_⟩
  have ha_ne : a t₁ ≠ 0 := by
    rw [← MaterialVec.mass_pos_iff, MaterialVec.mass_euclidean]
    change 0 < max t₁ 0 ^ 3; rw [max_eq_left ht₁.le]; positivity
  have ha_m : (a t₁).mass = t₁ ^ 3 := by
    rw [MaterialVec.mass_euclidean]; change ![max t₁ 0, max t₁ 0 ^ 3] (Fin.last 1) = t₁ ^ 3
    simp [max_eq_left ht₁.le]
  have ha_x : (a t₁).pointVec 0 = 1 / t₁ ^ 2 := by
    rw [MaterialVec.pointVec_of_ne_zero ha_ne, ha_m]
    simp [a, max_eq_left ht₁.le]; field_simp [ht₁.ne']
  have hm_arr : (fun i : Fin 2 ↦ (![a t₁, b t₁] i).mass) = ![t₁ ^ 3, 1] := by
    ext i; fin_cases i <;> [exact ha_m; exact MaterialVec.mass_ofMassPoint _ _ _]
  have hx_arr : (fun i : Fin 2 ↦ (![a t₁, b t₁] i).pointVec 0) = ![1 / t₁ ^ 2, 0] := by
    ext i; fin_cases i <;> simp [ha_x, b]
  have hbase := two_mul_cosh_le_oneDimDeformedMass_sq (k := k) (m := t₁ ^ 3) (x := 1 / t₁ ^ 2)
    hk (by positivity)
  have heval_m : (oneDimDeformedEvalEuclidean k ![a t₁, b t₁]).mass =
      oneDimDeformedMass k ![t₁ ^ 3, 1] ![1 / t₁ ^ 2, 0] := by
    rw [oneDimDeformedEvalEuclidean_def, MaterialVec.mass_ofMassPoint, hm_arr, hx_arr]
  set u := |k| / (2 * t₁ ^ 2)
  have hu_sq : u ^ 2 ≤ Real.exp (2 * u) := by
    calc u ^ 2 ≤ Real.exp u ^ 2 := (sq_le_sq₀ (by positivity) (Real.exp_pos u).le).mpr
          (by linarith [Real.add_one_le_exp u])
      _ = Real.exp (2 * u) := by rw [sq, ← Real.exp_add, two_mul]
  have hc : u ^ 2 ≤ 2 * Real.cosh (k * (1 / t₁ ^ 2)) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / t₁ ^ 2), Real.cosh_eq,
      ← show 2 * u = |k| * (1 / t₁ ^ 2) by dsimp [u]; field_simp [ht₁.ne']]
    linarith [Real.exp_pos (-(2 * u))]
  have hmul := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ t₁ ^ 3)
  have hval : t₁ ^ 3 * u ^ 2 = k ^ 2 / (4 * t₁) := by
    dsimp [u]; rw [div_pow, sq_abs]
    calc t₁ ^ 3 * (k ^ 2 / (2 * t₁ ^ 2) ^ 2) = (t₁ ^ 3 * k ^ 2) / (4 * t₁ ^ 4) := by ring
      _ = k ^ 2 / (4 * t₁) := by field_simp [ht₁.ne']
  have h4 : 4 ≤ k ^ 2 / (4 * t₁) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith [min_le_right (r / 2) (k ^ 2 / 16)])
  rw [heval_m]; linarith

/-! ### 2. Uniqueness of the Mass Center System on $\mathbb{E}^1$ -/

private def euclideanShift (p : ℝ) : ModelSpace .euclidean 1 ≃ᵢ ModelSpace .euclidean 1 :=
  euclideanOneCoordEquiv.trans (({
    toFun := (· + p), invFun := (· - p),
    left_inv := fun _ ↦ by ring, right_inv := fun _ ↦ by ring,
    isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ by simp [Real.dist_eq]
  } : ℝ ≃ᵢ ℝ).trans euclideanOneCoordEquiv.symm)

private lemma euclideanShift_apply_symm (p x : ℝ) :
    euclideanShift p (euclideanOneCoordEquiv.symm x) = euclideanOneCoordEquiv.symm (x + p) :=
  euclideanOneCoordEquiv.injective (by simp [euclideanShift])

/-- Additivity of the binary operation for any `MassCenterSystem .euclidean 1`. -/
theorem MassCenterSystem.op_eq_add_euclidean_one (F : MassCenterSystem .euclidean 1)
    (a b : MaterialVec .euclidean 1) : F.op a b = a + b := by
  refine op_eq_add_of_eq_mass_oneDim (by decide) F (fun u v hmass ↦ ?_) a b
  let ePt : ℝ → MaterialVec .euclidean 1 :=
    fun x ↦ MaterialVec.ofMassPoint 1 zero_le_one (euclideanOneCoordEquiv.symm x)
  let φ : ℝ → ℝ := fun d ↦ (F.op (ePt (-d)) (ePt d)).mass / 2
  have hsum_e : ∀ d : ℝ, ePt (-d) + ePt d = MaterialVec.scaleNonneg 2 zero_le_two (ePt 0) :=
    fun d ↦ MaterialVec.ext <| ambient_one_ext (by simp [ePt]) (by simp [ePt]; norm_num)
  have hφ_pos : ∀ d : ℝ, 0 < φ d := fun d ↦ div_pos ((MaterialVec.mass_pos_iff _).mpr <|
    (F.op_ne_zero_iff _ _).mpr <| by rw [hsum_e, ← MaterialVec.mass_pos_iff]; simp [ePt])
    zero_lt_two
  have hop_sym : ∀ (m : ℝ) (hm : 0 ≤ m) (c d : ℝ),
      F.op (MaterialVec.scaleNonneg m hm (ePt (c - d)))
        (MaterialVec.scaleNonneg m hm (ePt (c + d))) =
        MaterialVec.scaleNonneg (2 * m * φ d) (mul_nonneg (mul_nonneg zero_le_two hm)
          (hφ_pos d).le) (ePt c) := fun m hm c d ↦ by
    have h0 : F.op (ePt (-d)) (ePt d) =
        MaterialVec.scaleNonneg (2 * φ d) (by linarith [hφ_pos d]) (ePt 0) := by
      have hne : ePt (-d) + ePt d ≠ 0 := by rw [hsum_e, ← MaterialVec.mass_pos_iff]; simp [ePt]
      apply MaterialVec.ext
      rw [(F.op (ePt (-d)) (ePt d)).vec_eq_mass_smul_pointVec,
        F.pointVec_op_eq_pointVec_add_of_eq_mass (by simp [ePt]) hne, hsum_e,
        MaterialVec.pointVec_scaleNonneg_of_pos zero_lt_two, MaterialVec.vec_scaleNonneg,
        show (ePt 0).pointVec = (ePt 0).vec by
          rw [MaterialVec.pointVec_ofMassPoint_of_pos zero_lt_one, MaterialVec.vec_ofMassPoint,
            one_smul]]
      dsimp [φ]; congr 1; ring
    have hshift : ∀ x : ℝ,
        MaterialVec.mapIsometry (euclideanShift c) (ePt x) = ePt (x + c) := fun x ↦ by
      dsimp only [ePt]; rw [MaterialVec.mapIsometry_ofMassPoint, euclideanShift_apply_symm]
    rw [show c - d = -d + c by ring, show c + d = d + c by ring, ← hshift (-d), ← hshift d,
      F.op_scaleNonneg, F.mapIsometry_op, h0, MaterialVec.mapIsometry_scaleNonneg, hshift 0,
      zero_add, MaterialVec.scaleNonneg_scaleNonneg]
    exact scaleNonneg_congr (by ring) _ _ _
  have hφ0 : φ 0 = 1 := by
    have hov : F.op (ePt 0) (ePt 0) = MaterialVec.scaleNonneg 2 zero_le_two (ePt 0) := by
      conv_lhs => rw [(MaterialVec.scaleNonneg_one_left (ePt 0)).symm]
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
        F.op_overlapping 1 1 zero_le_one zero_le_one (ePt 0)
    have hm' := congrArg MaterialVec.mass hov; rw [MaterialVec.mass_scaleNonneg] at hm'
    dsimp [φ]; simp only [neg_zero]; linarith [show (ePt 0).mass = 1 by simp [ePt]]
  have hcheb : ∀ d : ℝ, φ (2 * d) = 2 * φ d ^ 2 - 1 := fun d ↦ by
    have hw1 : F.op (F.op (ePt (-2 * d)) (ePt 0)) (F.op (ePt 0) (ePt (2 * d))) =
        MaterialVec.scaleNonneg (4 * φ d ^ 2) (by positivity) (ePt 0) := by
      rw [show F.op (ePt (-2 * d)) (ePt 0) =
            MaterialVec.scaleNonneg (2 * φ d) (by linarith [hφ_pos d]) (ePt (-d)) by
          simpa [show -d - d = -2 * d by ring, show -d + d = 0 by ring] using
            hop_sym 1 zero_le_one (-d) d,
        show F.op (ePt 0) (ePt (2 * d)) =
            MaterialVec.scaleNonneg (2 * φ d) (by linarith [hφ_pos d]) (ePt d) by
          simpa [show d - d = 0 by ring, show d + d = 2 * d by ring] using
            hop_sym 1 zero_le_one d d]
      have hmid := hop_sym (2 * φ d) (by linarith [hφ_pos d]) 0 d
      simp only [zero_sub, zero_add] at hmid
      exact hmid.trans (scaleNonneg_congr (by ring) _ _ (ePt 0))
    have hw2 : F.op (F.op (ePt (-2 * d)) (ePt 0)) (F.op (ePt 0) (ePt (2 * d))) =
        MaterialVec.scaleNonneg (2 * φ (2 * d) + 2) (by linarith [hφ_pos (2 * d)]) (ePt 0) := by
      rw [F.op_assoc, ← F.op_assoc (ePt 0) (ePt 0) (ePt (2 * d)),
        F.op_comm (F.op (ePt 0) (ePt 0)) (ePt (2 * d)), ← F.op_assoc,
        show F.op (ePt (-2 * d)) (ePt (2 * d)) =
            MaterialVec.scaleNonneg (2 * φ (2 * d)) (by linarith [hφ_pos (2 * d)]) (ePt 0) by
          simpa [show 0 - 2 * d = -2 * d by ring, zero_add] using hop_sym 1 zero_le_one 0 (2 * d),
        show F.op (ePt 0) (ePt 0) = MaterialVec.scaleNonneg 2 zero_le_two (ePt 0) by
          simpa [sub_self, zero_add, hφ0] using hop_sym 1 zero_le_one 0 0, F.op_overlapping]
    have hm := congrArg MaterialVec.mass (hw1.symm.trans hw2)
    simp only [MaterialVec.mass_scaleNonneg, ePt, MaterialVec.mass_ofMassPoint, mul_one] at hm
    linarith
  have hφ_eq_one : ∀ d : ℝ, φ d = 1 := fun d ↦ by
    rcases lt_trichotomy (φ d) 1 with hlt | heq | hgt
    · have hind : ∀ j : ℕ, (2 : ℝ) ^ j * (1 - φ d) ≤ 1 - φ ((2 : ℝ) ^ j * d) := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
            rw [show (2 : ℝ) ^ (j + 1) * d = 2 * ((2 : ℝ) ^ j * d) by rw [pow_succ']; ring,
              hcheb ((2 : ℝ) ^ j * d), pow_succ']
            have hpj := hφ_pos ((2 : ℝ) ^ j * d)
            have hltj : φ ((2 : ℝ) ^ j * d) < 1 := by
              have : 0 < (2 : ℝ) ^ j * (1 - φ d) := mul_pos (by positivity) (by linarith)
              linarith
            nlinarith
      obtain ⟨j, hj⟩ :=
        exists_pow_lt_of_lt_one (sub_pos.mpr hlt) (by norm_num : (1 / 2 : ℝ) < 1)
      have hgt1 : 1 < (2 : ℝ) ^ j * (1 - φ d) := by
        have hmul := mul_lt_mul_of_pos_left hj (by positivity : 0 < (2 : ℝ) ^ j)
        rwa [one_div, inv_pow, mul_inv_cancel₀ (by positivity)] at hmul
      linarith [hind j, hφ_pos ((2 : ℝ) ^ j * d)]
    · exact heq
    · have hind : ∀ j : ℕ, (4 : ℝ) ^ j * (φ d - 1) ≤ φ ((2 : ℝ) ^ j * d) - 1 := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
            rw [show (2 : ℝ) ^ (j + 1) * d = 2 * ((2 : ℝ) ^ j * d) by rw [pow_succ']; ring,
              hcheb ((2 : ℝ) ^ j * d), pow_succ']
            have hge1 : 1 ≤ φ ((2 : ℝ) ^ j * d) := by
              have : 0 ≤ (4 : ℝ) ^ j * (φ d - 1) := mul_nonneg (by positivity) (by linarith)
              linarith
            nlinarith
      let seqL : ℕ → MaterialVec .euclidean 1 := fun j ↦
        MaterialVec.scaleNonneg ((1 / 3 : ℝ) ^ j) (by positivity) (ePt (-((2 : ℝ) ^ j * d)))
      let seqR : ℕ → MaterialVec .euclidean 1 := fun j ↦
        MaterialVec.scaleNonneg ((1 / 3 : ℝ) ^ j) (by positivity) (ePt ((2 : ℝ) ^ j * d))
      have hlim_seq : ∀ s : ℝ, Tendsto (fun j : ℕ ↦ MaterialVec.scaleNonneg ((1 / 3 : ℝ) ^ j)
          (by positivity) (ePt (s * ((2 : ℝ) ^ j * d)))) atTop (𝓝 0) := fun s ↦ by
        rw [(MaterialVec.isInducing_vec .euclidean 1).tendsto_nhds_iff, MaterialVec.vec_zero,
          show (MaterialVec.vec ∘ fun j : ℕ ↦ MaterialVec.scaleNonneg ((1 / 3 : ℝ) ^ j)
              (by positivity) (ePt (s * ((2 : ℝ) ^ j * d)))) = fun j ↦
              WithLp.toLp 2 ![(s * d) * (2 / 3 : ℝ) ^ j, (1 / 3 : ℝ) ^ j] from
            funext fun j ↦ ambient_one_ext (by
              simp only [Function.comp_apply, MaterialVec.vec_scaleNonneg, ePt,
                MaterialVec.vec_ofMassPoint, PiLp.smul_apply, smul_eq_mul,
                val_euclideanOneCoordEquiv_symm_zero, Matrix.cons_val_zero]
              rw [div_pow, div_pow, one_pow]; ring) (by simp [ePt]),
          show (0 : Ambient 1) = WithLp.toLp 2 ![0, 0] from ambient_one_ext rfl rfl]
        exact ((PiLp.continuous_toLp 2 _).tendsto ![0, 0]).comp (tendsto_pi_nhds.mpr fun i ↦ by
          fin_cases i
          · change Tendsto (fun j : ℕ ↦ (s * d) * (2 / 3 : ℝ) ^ j) atTop (𝓝 0)
            simpa only [mul_zero] using (tendsto_const_nhds (x := s * d)).mul
              (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
          · change Tendsto (fun j : ℕ ↦ (1 / 3 : ℝ) ^ j) atTop (𝓝 0)
            exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      have hL : Tendsto seqL atTop (𝓝 0) := by simpa [seqL] using hlim_seq (-1)
      have hR : Tendsto seqR atTop (𝓝 0) := by simpa [seqR] using hlim_seq 1
      have hop0 : Tendsto (fun j : ℕ ↦ (F.op (seqL j) (seqR j)).mass) atTop (𝓝 0) := by
        simpa only [Function.comp_def, F.op_zero_left, MaterialVec.mass_zero] using
          ((MaterialVec.continuous_mass .euclidean 1).tendsto (F.op 0 0)).comp
            ((F.continuous_op.tendsto (0, 0)).comp (hL.prodMk_nhds hR))
      have hge_const : ∀ j : ℕ, 2 * (φ d - 1) ≤ (F.op (seqL j) (seqR j)).mass := fun j ↦ by
        have hj_eq := hop_sym ((1 / 3 : ℝ) ^ j) (by positivity) 0 ((2 : ℝ) ^ j * d)
        simp only [zero_sub, zero_add] at hj_eq
        dsimp only [seqL, seqR]; rw [hj_eq, MaterialVec.mass_scaleNonneg]
        simp only [ePt, MaterialVec.mass_ofMassPoint, mul_one]
        have h43 : 1 ≤ (1 / 3 : ℝ) ^ j * (4 : ℝ) ^ j := by
          rw [← mul_pow]; exact one_le_pow₀ (by norm_num)
        have h1 := mul_le_mul_of_nonneg_left (hind j) (by positivity : 0 ≤ 2 * (1 / 3 : ℝ) ^ j)
        nlinarith [show (0 : ℝ) ≤ (1 / 3 : ℝ) ^ j by positivity]
      linarith [ge_of_tendsto hop0 (Filter.Eventually.of_forall hge_const)]
  by_cases hu : u = 0
  · subst hu; rw [(v.mass_eq_zero_iff).mp (by simpa using hmass.symm)]; simp
  · set x₁ := u.pointVec 0; set x₂ := v.pointVec 0
    set c := (x₁ + x₂) / 2; set d := (x₂ - x₁) / 2
    have hu_e : u = MaterialVec.scaleNonneg u.mass u.mass_nonneg (ePt (c - d)) := by
      conv_lhs => rw [eq_ofMassPoint_euc u]
      exact MaterialVec.ext (ambient_one_ext
        (by
          simp only [MaterialVec.vec_ofMassPoint, MaterialVec.vec_scaleNonneg, ePt,
            PiLp.smul_apply, smul_eq_mul, val_euclideanOneCoordEquiv_symm_zero, x₁, c, d]
          ring)
        (by simp [MaterialVec.vec_ofMassPoint, MaterialVec.vec_scaleNonneg, ePt]))
    have hv_e : v = MaterialVec.scaleNonneg u.mass u.mass_nonneg (ePt (c + d)) := by
      conv_lhs => rw [eq_ofMassPoint_euc v]
      exact MaterialVec.ext (ambient_one_ext
        (by
          simp only [MaterialVec.vec_ofMassPoint, MaterialVec.vec_scaleNonneg, ePt,
            PiLp.smul_apply, smul_eq_mul, val_euclideanOneCoordEquiv_symm_zero, hmass, x₂, c, d]
          ring)
        (by
          simp only [MaterialVec.vec_ofMassPoint, MaterialVec.vec_scaleNonneg, ePt,
            PiLp.smul_apply, smul_eq_mul, val_euclideanOneCoordEquiv_symm_one, mul_one, hmass]))
    rw [hu_e, hv_e, hop_sym]
    exact MaterialVec.ext <| ambient_one_ext
      (by
        simp only [MaterialVec.vec_scaleNonneg, MaterialVec.vec_add, ePt,
          MaterialVec.vec_ofMassPoint, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
          val_euclideanOneCoordEquiv_symm_zero, hφ_eq_one d]
        ring)
      (by
        simp only [MaterialVec.vec_scaleNonneg, MaterialVec.vec_add, ePt,
          MaterialVec.vec_ofMassPoint, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
          val_euclideanOneCoordEquiv_symm_one, hφ_eq_one d]
        ring)

theorem MassCenterSystem.eq_canonicalMassCenterSystem_euclidean_one
    (F : MassCenterSystem .euclidean 1) : F = canonicalMassCenterSystem .euclidean 1 :=
  MassCenterSystem.ext_op fun a b ↦
    (F.op_eq_add_euclidean_one a b).trans (canonicalMassCenterSystem_op a b).symm

/-- Uniqueness instance for `MassCenterSystem .euclidean 1`. -/
instance instUniqueMassCenterSystemEuclideanOne : Unique (MassCenterSystem .euclidean 1) where
  default := canonicalMassCenterSystem .euclidean 1
  uniq F := F.eq_canonicalMassCenterSystem_euclidean_one

/-- There do not exist two distinct mass center systems on $\mathbb{E}^1$ satisfying all six
axioms (including ambient-cone zero-mass continuity). -/
theorem not_exists_distinct_massCenterSystem_euclidean_one :
    ¬ ∃ F₁ F₂ : MassCenterSystem .euclidean 1, F₁ ≠ F₂ := fun ⟨F₁, F₂, hne⟩ ↦
  hne (Subsingleton.elim F₁ F₂)

/-- Non-vacuity: `MassCenterSystem .euclidean 1` is nonempty (witnessed by the canonical system). -/
theorem nonempty_massCenterSystem_euclidean_one : Nonempty (MassCenterSystem .euclidean 1) :=
  ⟨canonicalMassCenterSystem .euclidean 1⟩

/-! ### 3. Trigonometric Counterpart $\mathcal{F}_k^s$ on $\mathbb{E}^1$ -/

/-- Trigonometric counterpart $\mathcal{F}_k^s$ on $\mathbb{E}^1$. -/
def oneDimTrigEvalEuclidean (k : ℝ) {N : ℕ} (a : Fin N → MaterialVec .euclidean 1) :
    MaterialVec .euclidean 1 :=
  let m := fun i ↦ (a i).mass; let x := fun i ↦ (a i).pointVec 0
  let M := Real.sqrt ((∑ i, m i ^ 2) +
    2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), m i * m j * Real.cos (k * (x i - x j)))
  let X := if M = 0 ∨ k = 0 then 0 else k⁻¹ * Real.arcsin (M⁻¹ * ∑ i, m i * Real.sin (k * x i))
  MaterialVec.ofMassPoint M (Real.sqrt_nonneg _) (euclideanOneCoordEquiv.symm X)

theorem oneDimTrigEvalEuclidean_def (k : ℝ) {N : ℕ} (a : Fin N → MaterialVec .euclidean 1) :
    oneDimTrigEvalEuclidean k a =
      let m := fun i ↦ (a i).mass; let x := fun i ↦ (a i).pointVec 0
      let M := Real.sqrt ((∑ i, m i ^ 2) + 2 * ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (i < ·), m i * m j * Real.cos (k * (x i - x j)))
      let X := if M = 0 ∨ k = 0 then 0
        else k⁻¹ * Real.arcsin (M⁻¹ * ∑ i, m i * Real.sin (k * x i))
      MaterialVec.ofMassPoint M (Real.sqrt_nonneg _) (euclideanOneCoordEquiv.symm X) := by rfl

/-- Reflection invariance and single-point failure of $\mathcal{F}_k^s$ ($k, m > 0$). -/
theorem oneDimTrigEvalEuclidean_reflection_and_single_point_counterexample
    {k m : ℝ} (hk : 0 < k) (hm : 0 < m) :
    (∀ {N : ℕ} (a : Fin N → MaterialVec .euclidean 1),
      oneDimTrigEvalEuclidean k
        (fun i ↦ MaterialVec.mapIsometry (pointInvolution (ModelSpace.basePoint .euclidean 1))
          (a i)) =
        MaterialVec.mapIsometry (pointInvolution (ModelSpace.basePoint .euclidean 1))
          (oneDimTrigEvalEuclidean k a)) ∧
    oneDimTrigEvalEuclidean k
        ![MaterialVec.ofMassPoint m hm.le (euclideanOneCoordEquiv.symm (Real.pi / k))] =
      MaterialVec.ofMassPoint m hm.le (euclideanOneCoordEquiv.symm 0) ∧
    oneDimTrigEvalEuclidean k
        ![MaterialVec.ofMassPoint m hm.le (euclideanOneCoordEquiv.symm (Real.pi / k))] ≠
      MaterialVec.ofMassPoint m hm.le (euclideanOneCoordEquiv.symm (Real.pi / k)) := by
  have hsingle : oneDimTrigEvalEuclidean k
      ![MaterialVec.ofMassPoint m hm.le (euclideanOneCoordEquiv.symm (Real.pi / k))] =
      MaterialVec.ofMassPoint m hm.le (euclideanOneCoordEquiv.symm 0) := by
    have h00 : (Finset.univ.filter ((0 : Fin 1) < ·)) = ∅ := by decide
    have hpv_m : (MaterialVec.ofMassPoint m hm.le
        (euclideanOneCoordEquiv.symm (Real.pi / k))).pointVec 0 = Real.pi / k := by
      rw [MaterialVec.pointVec_ofMassPoint_of_pos hm, val_euclideanOneCoordEquiv_symm_zero]
    rw [oneDimTrigEvalEuclidean_def]
    simp only [Fin.sum_univ_one, h00, Finset.sum_empty, mul_zero, add_zero, Matrix.cons_val_zero,
      MaterialVec.mass_ofMassPoint, Real.sqrt_sq hm.le, hpv_m, mul_div_cancel₀ _ hk.ne',
      Real.sin_pi, Real.arcsin_zero]
    exact MaterialVec.ext (by split_ifs <;> simp [MaterialVec.vec_ofMassPoint])
  refine ⟨fun {N} a ↦ ?_, hsingle, fun heq ↦ ?_⟩
  · set g := pointInvolution (ModelSpace.basePoint .euclidean 1)
    have hg_symm : ∀ z : ℝ, g (euclideanOneCoordEquiv.symm z) = euclideanOneCoordEquiv.symm (-z) :=
      fun z ↦ ModelSpace.ext <| ambient_one_ext
        (by simp [g, val_pointInvolution_euclidean, ModelSpace.val_basePoint])
        (by simp [g, val_pointInvolution_euclidean, ModelSpace.val_basePoint]; norm_num)
    have hpv : ∀ u : MaterialVec .euclidean 1,
        (MaterialVec.mapIsometry g u).pointVec 0 = -u.pointVec 0 := fun u ↦ by
      by_cases hu : u = 0; · subst hu; simp
      · rw [MaterialVec.pointVec_mapIsometry g hu]
        simp [g, val_pointInvolution_euclidean, ModelSpace.val_basePoint]
    rw [oneDimTrigEvalEuclidean_def, oneDimTrigEvalEuclidean_def]
    simp only [MaterialVec.mass_mapIsometry, hpv, MaterialVec.mapIsometry_ofMassPoint, hg_symm]
    have hrad : (∑ i : Fin N, (a i).mass ^ 2) + 2 * ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (i < ·), (a i).mass * (a j).mass *
          Real.cos (k * (-((a i).pointVec 0) - -((a j).pointVec 0))) =
        (∑ i : Fin N, (a i).mass ^ 2) + 2 * ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (i < ·), (a i).mass * (a j).mass *
          Real.cos (k * ((a i).pointVec 0 - (a j).pointVec 0)) := by
      congr 2; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show k * (-((a i).pointVec 0) - -((a j).pointVec 0)) =
        -(k * ((a i).pointVec 0 - (a j).pointVec 0)) by ring, Real.cos_neg]
    apply MaterialVec.ext; simp only [MaterialVec.vec_ofMassPoint, hrad]
    split_ifs <;> simp [mul_neg, Real.sin_neg, Finset.sum_neg_distrib, Real.arcsin_neg]
  · have hv := congrArg (fun u : MaterialVec .euclidean 1 ↦ u.vec 0) (hsingle.symm.trans heq)
    simp only [MaterialVec.vec_ofMassPoint, PiLp.smul_apply, smul_eq_mul,
      val_euclideanOneCoordEquiv_symm_zero, mul_zero] at hv
    linarith [mul_pos hm (div_pos Real.pi_pos hk)]

/-- Failure of translation invariance (hence isometry invariance) for $\mathcal{F}_k^s$ ($k > 0$):
translating by $p = \pi / k$ maps $m(0, 1) \mapsto m(\pi/k, 1)$, where $\mathcal{F}_k^s$ folds back
to $m(0, 1)$. -/
theorem not_translation_invariant_oneDimTrigEvalEuclidean {k m : ℝ} (hk : 0 < k) (hm : 0 < m) :
    ∃ (g : ModelSpace .euclidean 1 ≃ᵢ ModelSpace .euclidean 1)
      (a : Fin 1 → MaterialVec .euclidean 1),
      (∀ x : ℝ, g (euclideanOneCoordEquiv.symm x) =
        euclideanOneCoordEquiv.symm (x + Real.pi / k)) ∧
        oneDimTrigEvalEuclidean k (fun i ↦ MaterialVec.mapIsometry g (a i)) ≠
          MaterialVec.mapIsometry g (oneDimTrigEvalEuclidean k a) := by
  let g := euclideanShift (Real.pi / k)
  let a₀ := MaterialVec.ofMassPoint m hm.le (euclideanOneCoordEquiv.symm 0)
  refine ⟨g, ![a₀], fun x ↦ euclideanShift_apply_symm (Real.pi / k) x, fun heq ↦ ?_⟩
  have ha₀ : oneDimTrigEvalEuclidean k ![a₀] = a₀ := by
    have h00 : (Finset.univ.filter ((0 : Fin 1) < ·)) = ∅ := by decide
    have hpv0 : a₀.pointVec 0 = 0 := by
      dsimp only [a₀]
      rw [MaterialVec.pointVec_ofMassPoint_of_pos hm, val_euclideanOneCoordEquiv_symm_zero]
    rw [oneDimTrigEvalEuclidean_def]
    simp only [Fin.sum_univ_one, h00, Finset.sum_empty, mul_zero, add_zero, Matrix.cons_val_zero,
      a₀, MaterialVec.mass_ofMassPoint, Real.sqrt_sq hm.le, hpv0, Real.sin_zero, Real.arcsin_zero]
    exact MaterialVec.ext (by split_ifs <;> simp [MaterialVec.vec_ofMassPoint])
  have hlhs : (fun i : Fin 1 ↦ MaterialVec.mapIsometry g (![a₀] i)) =
      ![MaterialVec.ofMassPoint m hm.le (euclideanOneCoordEquiv.symm (Real.pi / k))] := by
    ext i; fin_cases i
    simp [a₀, MaterialVec.mapIsometry_ofMassPoint, g, euclideanShift_apply_symm]
  have hrhs : MaterialVec.mapIsometry g (oneDimTrigEvalEuclidean k ![a₀]) =
      MaterialVec.ofMassPoint m hm.le (euclideanOneCoordEquiv.symm (Real.pi / k)) := by
    rw [ha₀]; dsimp only [a₀]
    rw [MaterialVec.mapIsometry_ofMassPoint, show g (euclideanOneCoordEquiv.symm 0) =
      euclideanOneCoordEquiv.symm (Real.pi / k) by simpa using euclideanShift_apply_symm _ 0]
  rw [hlhs, hrhs, (oneDimTrigEvalEuclidean_reflection_and_single_point_counterexample hk hm).2.1]
    at heq
  have hv := congrArg (fun u : MaterialVec .euclidean 1 ↦ u.vec 0) heq
  simp only [MaterialVec.vec_ofMassPoint, PiLp.smul_apply, smul_eq_mul,
    val_euclideanOneCoordEquiv_symm_zero, mul_zero] at hv
  linarith [mul_pos hm (div_pos Real.pi_pos hk)]

/-- Failure of general isometry invariance for $\mathcal{F}_k^s$ ($k > 0$). -/
theorem not_isometry_invariant_oneDimTrigEvalEuclidean {k : ℝ} (hk : 0 < k) :
    ¬ ∀ (g : ModelSpace .euclidean 1 ≃ᵢ ModelSpace .euclidean 1)
      (a : Fin 1 → MaterialVec .euclidean 1),
      oneDimTrigEvalEuclidean k (fun i ↦ MaterialVec.mapIsometry g (a i)) =
        MaterialVec.mapIsometry g (oneDimTrigEvalEuclidean k a) := by
  intro hall
  obtain ⟨g, a, _, hne⟩ := not_translation_invariant_oneDimTrigEvalEuclidean hk zero_lt_one
  exact hne (hall g a)

end Papers.arxiv_2412_03080

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Colombo, Peter Schlosser,
   "Interpolation between domains of powers of operators in quaternionic Banach spaces",
   arXiv:2402.10383, https://arxiv.org/abs/2402.10383, DOI: https://doi.org/10.1090/proc/17020.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10383.MinimalGrowthPowers

/-!
# Pseudo $S$-Resolvent Characterization of $(X, D(T^n))_{\theta, p}$

This module formalizes the pseudo $S$-resolvent characterization of real interpolation spaces
between a right quaternionic Banach space $X$ and iterated operator power domains $D(T^n)$ from
Section 3 of Fabrizio Colombo and Peter Schlosser, *"Interpolation between domains of powers of
operators in quaternionic Banach spaces"* (`arXiv:2402.10383v1`), under standard Lean axioms.

It covers: (1) the compatible couple `domainPowOrigCouple T n` of $(X, D(T^n))$ in $X$ and the
isometric equivalence $(X + D(T^n)) \simeq X$ (`domainPowOrigSumEquiv`); (2) the parity-split
pseudo $S$-resolvent profile `psiResolvent`, axial slice independence over $\mathbb{S}$, ray
continuity, and $\mathrm{d}t/t$-measurability; (3) forward and reverse trinomial $K$-functional
bounds; (4) the $L^p_*(0, \infty)$ membership characterization and two-sided norm equivalence with
`resolventStarNorm` ($n \ge 1$); and (5) intended-domain non-vacuity on `diagMultOp` over
$\ell^2(\mathbb{N}, \mathbb{H})$ for both odd ($n = 1$) and even ($n = 2$) powers.

## Main declarations

- `Papers.arxiv_2402_10383.domainPowOrigCouple`,
  `Papers.arxiv_2402_10383.domainPowOrigSumEquiv`,
  `Papers.arxiv_2402_10383.completeSpace_domainPowOrigInterp`
- `Papers.arxiv_2402_10383.psiResolvent`, `Papers.arxiv_2402_10383.psiResolvent_eq_sRayPoint`,
  `Papers.arxiv_2402_10383.continuousOn_psiResolvent`,
  `Papers.arxiv_2402_10383.aestronglyMeasurable_rpow_mul_psiResolvent`
- `Papers.arxiv_2402_10383.psiResolvent_le_kFunctional`,
  `Papers.arxiv_2402_10383.kFunctional_inv_pow_le_norm`,
  `Papers.arxiv_2402_10383.kFunctional_inv_pow_le_psiResolvent`
- `Papers.arxiv_2402_10383.resolventStarNorm`,
  `Papers.arxiv_2402_10383.mem_range_domainPowOrigInterp_iff_memLp`,
  `Papers.arxiv_2402_10383.mem_range_domainPowOrigInterp_iff_eLpNorm_lt_top`,
  `Papers.arxiv_2402_10383.exists_norm_equiv_resolventStarNorm`
- `Papers.arxiv_2402_10383.nonvacuity_resolventCharacterization_diagMultOp`

## Source correspondence & errata

Corresponds to `main.tex` (`arXiv:2402.10383v1`), Theorem 3.5
(`\label{thm_X_DTn_characterization}`, lines 388–486, with $n \in \mathbb{N} = \{1, 2, \dots\}$).
Lines 424, 428–430, 437 write $(1 + M)^{\lceil n/2 \rceil}$ for $(1 + 3M)^{\lceil n/2 \rceil}$,
line 455 writes $t^{n-\beta-\gamma}$ for $t^{n-\beta-2\gamma}$, line 472 omits $4^n$ before
$(1 + 3M)^n \|x\| / t^n$, and for odd $n$ in lines 465–468 we split at $2\alpha + \beta \ge n$ vs
$2\alpha + \beta < n$ so the $2\alpha + \beta = n$ trinomial terms factor via bounded
$Q^{-(n-1)/2}(T) T^n Q^{-(n+1)/2}(T) x$, yielding Eq. (3.15) unchanged.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology MulOpposite Quaternion
open scoped Quaternion RightActions ENNReal NNReal Nat Papers.arxiv_2402_10383

namespace Papers.arxiv_2402_10383

/-! ### 1. The Compatible Couple $(X, D(T^n))$ in $X$ and Isometric Sum Identification -/

section DomainPowOrigCouple

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X]
  [NormSMulClass ℍᵐᵒᵖ X] [IsScalarTower ℝ ℍᵐᵒᵖ X]

/-- The quaternionic compatible couple $(X, D(T^n))$ embedded into $X$ via `.id` and `valCLM`. -/
def domainPowOrigCouple (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ) :
    QuatCompatibleCouple X (DomainPowSpace T n) X :=
  QuatCompatibleCouple.ofCLM (.id ℍᵐᵒᵖ X) (DomainPowSpace.valCLM T n)
    Function.injective_id (DomainSpace.valCLM_injective (T := iteratedOp T n))

@[simp, grind =] theorem domainPowOrigCouple_realCouple_embed₀_apply (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ)
    (x : X) : (domainPowOrigCouple T n).realCouple.embed₀ x = x := rfl
@[simp, grind =] theorem domainPowOrigCouple_realCouple_embed₁_apply (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ)
    (b : DomainPowSpace T n) : (domainPowOrigCouple T n).realCouple.embed₁ b = b.val := rfl
@[grind =] theorem domainPowOrigCouple_embed₀_apply (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ) (x : X) :
    (domainPowOrigCouple T n).embed₀ x = x := rfl
@[grind =] theorem domainPowOrigCouple_embed₁_apply (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ)
    (b : DomainPowSpace T n) : (domainPowOrigCouple T n).embed₁ b = b.val := rfl
@[grind =] theorem domainPowOrigCouple_sumSpaceEmbed_fstToSum (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ)
    (x : X) : (domainPowOrigCouple T n).sumSpaceEmbed ((domainPowOrigCouple T n).fstToSum x) = x :=
  by simp
@[grind =] theorem domainPowOrigCouple_sumSpaceEmbed_sndToSum (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ)
    (b : DomainPowSpace T n) :
    (domainPowOrigCouple T n).sumSpaceEmbed ((domainPowOrigCouple T n).sndToSum b) = b.val := by
  simp

/-- Every element of $X + D(T^n)$ equals `fstToSum` of its ambient image in $X$. -/
@[simp, grind =] theorem domainPowOrigCouple_fstToSum_sumSpaceEmbed (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ)
    (u : (domainPowOrigCouple T n).SumSpace) :
    (domainPowOrigCouple T n).fstToSum ((domainPowOrigCouple T n).sumSpaceEmbed u) = u :=
  (domainPowOrigCouple T n).sumSpaceEmbed_injective
    (domainPowOrigCouple_sumSpaceEmbed_fstToSum T n _)

/-- The ambient inclusion $X + D(T^n) \to X$ is norm-preserving (`‖u‖_{X + D(T^n)} = ‖u‖_X`). -/
@[simp, grind =] theorem norm_domainPowOrigCouple_sumSpaceEmbed (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ)
    (u : (domainPowOrigCouple T n).SumSpace) :
    ‖(domainPowOrigCouple T n).sumSpaceEmbed u‖ = ‖u‖ := by
  let C := domainPowOrigCouple T n
  refine le_antisymm ?_ ?_
  · rw [TauCeti.CompatibleCouple.le_norm_sumSpace_iff]; intro a b hab
    have hu : C.sumSpaceEmbed u = a + b.val := by
      change C.realCouple.sumSpaceEmbed u = a + b.val
      rw [← hab, map_add, TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum,
        TauCeti.CompatibleCouple.sumSpaceEmbed_sndToSum]; rfl
    exact hu ▸ (norm_add_le a b.val).trans (add_le_add le_rfl b.norm_val_le)
  · calc ‖u‖ = ‖C.realCouple.fstToSum (C.sumSpaceEmbed u)‖ := by
          rw [← C.fstToSum_apply, domainPowOrigCouple_fstToSum_sumSpaceEmbed]
      _ ≤ ‖C.sumSpaceEmbed u‖ := C.realCouple.norm_fstToSum_le _

/-- Embedding $x \in X$ into $X + D(T^n)$ preserves the norm (`‖fstToSum x‖ = ‖x‖`). -/
@[simp, grind =] theorem norm_domainPowOrigCouple_fstToSum (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ) (x : X) :
    ‖(domainPowOrigCouple T n).fstToSum x‖ = ‖x‖ := by
  rw [← norm_domainPowOrigCouple_sumSpaceEmbed T n ((domainPowOrigCouple T n).fstToSum x),
    domainPowOrigCouple_sumSpaceEmbed_fstToSum]

/-- Right $\mathbb{H}$-linear isometric equivalence $(X + D(T^n)) \simeq X$. -/
def domainPowOrigSumEquiv (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ) :
    (domainPowOrigCouple T n).SumSpace ≃ₗᵢ[ℍᵐᵒᵖ] X :=
  let C := domainPowOrigCouple T n
  mkQuatLIE (X := C.SumSpace) (Y := X)
    { toLinearEquiv :=
        { toFun := C.realCouple.sumSpaceEmbed, invFun := C.realCouple.fstToSum
          map_add' := C.realCouple.sumSpaceEmbed.map_add
          map_smul' := C.realCouple.sumSpaceEmbed.map_smul
          left_inv := fun u ↦ by
            rw [← C.fstToSum_apply]; exact domainPowOrigCouple_fstToSum_sumSpaceEmbed T n u
          right_inv := fun _ ↦ by rw [TauCeti.CompatibleCouple.sumSpaceEmbed_fstToSum]; rfl }
      norm_map' := norm_domainPowOrigCouple_sumSpaceEmbed T n }
    fun u s ↦ C.sumSpaceEmbed.map_smul (op s) u

@[simp, grind =] theorem domainPowOrigSumEquiv_apply (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ)
    (u : (domainPowOrigCouple T n).SumSpace) :
    domainPowOrigSumEquiv T n u = (domainPowOrigCouple T n).sumSpaceEmbed u := rfl
@[simp, grind =] theorem domainPowOrigSumEquiv_symm_apply (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ) (x : X) :
    (domainPowOrigSumEquiv T n).symm x = (domainPowOrigCouple T n).fstToSum x := rfl

/-- Sum-space decompositions of `fstToSum x` in $X + D(T^n)$ correspond to $a + b = x$ in $X$. -/
theorem domainPowOrigCouple_fstToSum_add_sndToSum_eq_iff (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ)
    (a : X) (b : DomainPowSpace T n) (x : X) :
    (domainPowOrigCouple T n).fstToSum a + (domainPowOrigCouple T n).sndToSum b =
      (domainPowOrigCouple T n).fstToSum x ↔ a + b.val = x := by
  refine ⟨fun h ↦ ?_, fun h ↦ (domainPowOrigCouple T n).sumSpaceEmbed_injective ?_⟩
  · simpa [map_add] using congrArg (domainPowOrigCouple T n).sumSpaceEmbed h
  · simp [map_add, h]

private lemma domainPowOrigCouple_realFst_add_snd_eq_iff (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ)
    (a : X) (b : DomainPowSpace T n) (x : X) :
    (domainPowOrigCouple T n).realCouple.fstToSum a +
      (domainPowOrigCouple T n).realCouple.sndToSum b =
        (domainPowOrigCouple T n).realCouple.fstToSum x ↔ a + b.val = x := by
  rw [← (domainPowOrigCouple T n).fstToSum_apply, ← (domainPowOrigCouple T n).sndToSum_apply,
    ← (domainPowOrigCouple T n).fstToSum_apply, domainPowOrigCouple_fstToSum_add_sndToSum_eq_iff]

/-- Completeness of $(X, D(T^n))_{\theta, p}$ ($p \in [1, \infty]$) for minimal-growth $T$. -/
theorem completeSpace_domainPowOrigInterp [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) (n : ℕ) (θ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace ((domainPowOrigCouple T n).InterpSpace θ p) := by
  let _ : CompleteSpace (DomainPowSpace T n) := completeSpace_domainPowSpace T hT n
  exact (domainPowOrigCouple T n).completeSpace_interpSpace θ p

/-- Membership of $x \in X$ in the ambient image of $(X, D(T^n))_{\theta, p}$ via `kMethodENorm`. -/
theorem mem_range_domainPowOrigInterp_iff_kMethodENorm_lt_top (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ)
    (θ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {x : X} :
    x ∈ Set.range ((domainPowOrigCouple T n).sumSpaceEmbed ∘ (domainPowOrigCouple T n).toSum θ p) ↔
      (domainPowOrigCouple T n).realCouple.kMethodENorm θ p
        ((domainPowOrigCouple T n).realCouple.fstToSum x) < ∞ := by
  let C := domainPowOrigCouple T n
  rw [← TauCeti.CompatibleCouple.mem_kMethod_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hx ↦
    ⟨TauCeti.CompatibleCouple.KMethodSpace.mk (C.realCouple.fstToSum x) hx, ?_⟩⟩
  · have hsum : C.realCouple.fstToSum x = TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u := by
      rw [← C.fstToSum_apply, ← hu, Function.comp_apply,
        domainPowOrigCouple_fstToSum_sumSpaceEmbed, C.toSum_apply]
    exact hsum ▸ TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mem u
  · rw [Function.comp_apply, C.toSum_apply, TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mk,
      ← C.fstToSum_apply, domainPowOrigCouple_sumSpaceEmbed_fstToSum]

end DomainPowOrigCouple

/-! ### 2. Parity-Split Pseudo $S$-Resolvent Profile $\psi_x(t)$ -/

section PsiResolvent

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X]
  [IsScalarTower ℝ ℍᵐᵒᵖ X]

/-- Parity-split pseudo $S$-resolvent profile $\psi_x(t)$ along ray angle $\omega$ (Eq. (3.7)). -/
def psiResolvent (T : X →ₗ.[ℍᵐᵒᵖ] X) (ω : ℝ) (n : ℕ) (x : X) (t : ℝ) : ℝ :=
  if Even n then ‖iteratedMulSResolventOp T (rayPointCanonical t ω) n (n / 2) x‖
  else ‖iteratedMulSResolventOp T (rayPointCanonical t ω) (n + 1) ((n + 1) / 2) x‖ +
    t * ‖iteratedMulSResolventOp T (rayPointCanonical t ω) n ((n + 1) / 2) x‖

theorem psiResolvent_def (T : X →ₗ.[ℍᵐᵒᵖ] X) (ω : ℝ) (n : ℕ) (x : X) (t : ℝ) :
    psiResolvent T ω n x t =
      if Even n then ‖iteratedMulSResolventOp T (rayPointCanonical t ω) n (n / 2) x‖
      else ‖iteratedMulSResolventOp T (rayPointCanonical t ω) (n + 1) ((n + 1) / 2) x‖ +
        t * ‖iteratedMulSResolventOp T (rayPointCanonical t ω) n ((n + 1) / 2) x‖ := rfl

theorem psiResolvent_of_even (T : X →ₗ.[ℍᵐᵒᵖ] X) (ω : ℝ) {n : ℕ} (hn : Even n) (x : X) (t : ℝ) :
    psiResolvent T ω n x t = ‖iteratedMulSResolventOp T (rayPointCanonical t ω) n (n / 2) x‖ := by
  simp [psiResolvent, hn]
theorem psiResolvent_of_not_even (T : X →ₗ.[ℍᵐᵒᵖ] X) (ω : ℝ) {n : ℕ} (hn : ¬ Even n)
    (x : X) (t : ℝ) : psiResolvent T ω n x t =
      ‖iteratedMulSResolventOp T (rayPointCanonical t ω) (n + 1) ((n + 1) / 2) x‖ +
        t * ‖iteratedMulSResolventOp T (rayPointCanonical t ω) n ((n + 1) / 2) x‖ := by
  simp [psiResolvent, hn]
theorem psiResolvent_of_odd (T : X →ₗ.[ℍᵐᵒᵖ] X) (ω : ℝ) {n : ℕ} (hn : Odd n) (x : X) (t : ℝ) :
    psiResolvent T ω n x t =
      ‖iteratedMulSResolventOp T (rayPointCanonical t ω) (n + 1) ((n + 1) / 2) x‖ +
        t * ‖iteratedMulSResolventOp T (rayPointCanonical t ω) n ((n + 1) / 2) x‖ := by
  simp [psiResolvent, Nat.not_even_iff_odd.mpr hn]

/-- Axial slice independence of `psiResolvent` across all imaginary units $I \in \mathbb{S}$. -/
theorem psiResolvent_eq_sRayPoint (T : X →ₗ.[ℍᵐᵒᵖ] X) (ω : ℝ) (n : ℕ) (x : X) (t : ℝ)
    {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) : psiResolvent T ω n x t =
      if Even n then ‖iteratedMulSResolventOp T (sRayPoint t ω I) n (n / 2) x‖
      else ‖iteratedMulSResolventOp T (sRayPoint t ω I) (n + 1) ((n + 1) / 2) x‖ +
        t * ‖iteratedMulSResolventOp T (sRayPoint t ω I) n ((n + 1) / 2) x‖ := by
  simp only [psiResolvent, iteratedMulSResolventOp_sRayPoint_eq_rayPointCanonical T t ω hI]

@[simp, grind =] theorem psiResolvent_zero (T : X →ₗ.[ℍᵐᵒᵖ] X) (ω : ℝ) (n : ℕ) (t : ℝ) :
    psiResolvent T ω n 0 t = 0 := by by_cases hn : Even n <;> simp [psiResolvent, hn]
theorem psiResolvent_nonneg (T : X →ₗ.[ℍᵐᵒᵖ] X) (ω : ℝ) (n : ℕ) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ psiResolvent T ω n x t := by
  by_cases hn : Even n <;> simp only [psiResolvent, hn, ↓reduceIte] <;> positivity

/-- Subadditivity of `psiResolvent` in the vector argument for $t \ge 0$. -/
theorem psiResolvent_add_le (T : X →ₗ.[ℍᵐᵒᵖ] X) (ω : ℝ) (n : ℕ) (x y : X) {t : ℝ} (ht : 0 ≤ t) :
    psiResolvent T ω n (x + y) t ≤ psiResolvent T ω n x t + psiResolvent T ω n y t := by
  let s := rayPointCanonical t ω
  by_cases hn : Even n
  · simp only [psiResolvent, hn, ↓reduceIte, map_add]; exact norm_add_le _ _
  · simp only [psiResolvent, hn, ↓reduceIte, map_add]
    linarith [norm_add_le (iteratedMulSResolventOp T s (n + 1) ((n + 1) / 2) x)
        (iteratedMulSResolventOp T s (n + 1) ((n + 1) / 2) y),
      mul_le_mul_of_nonneg_left (norm_add_le (iteratedMulSResolventOp T s n ((n + 1) / 2) x)
        (iteratedMulSResolventOp T s n ((n + 1) / 2) y)) ht]

/-- Right quaternionic scalar homogeneity of `psiResolvent`. -/
@[simp, grind =] theorem psiResolvent_op_smul [NormSMulClass ℍᵐᵒᵖ X] (T : X →ₗ.[ℍᵐᵒᵖ] X) (ω : ℝ)
    (n : ℕ) (x : X) (s : ℍ) (t : ℝ) :
    psiResolvent T ω n (x <• s) t = psiResolvent T ω n x t * ‖s‖ := by
  by_cases hn : Even n <;>
    simp only [psiResolvent, hn, ↓reduceIte, clm_map_op_smul, norm_op_smul]
  ring

/-- Continuity of $t \mapsto \psi_x(t)$ on $(0, \infty)$ for a minimal-growth operator $T$. -/
theorem continuousOn_psiResolvent [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) (n : ℕ) (x : X) :
    ContinuousOn (psiResolvent T ω n x) (Set.Ioi 0) := by
  have hI := Quaternion.imI_mem_imaginaryUnitSphere
  by_cases hn : Even n
  · obtain ⟨k, hk⟩ := hn
    exact (continuous_norm.comp_continuousOn (continuousOn_iteratedMulSResolventOp_sRayPoint_apply
      T hT hI (by omega) x)).congr fun t _ ↦ psiResolvent_of_even T ω ⟨k, hk⟩ x t
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hn
    exact ((continuous_norm.comp_continuousOn (continuousOn_iteratedMulSResolventOp_sRayPoint_apply
        T hT hI (by omega : n + 1 ≤ 2 * ((n + 1) / 2)) x)).add
      (continuousOn_id.mul (continuous_norm.comp_continuousOn
        (continuousOn_iteratedMulSResolventOp_sRayPoint_apply T hT hI
          (by omega : n ≤ 2 * ((n + 1) / 2)) x)))).congr
      fun t _ ↦ psiResolvent_of_not_even T ω hn x t

/-- Strong measurability of $t \mapsto t^{n\theta} \psi_x(t)$ with respect to $\mathrm{d}t / t$. -/
theorem aestronglyMeasurable_rpow_mul_psiResolvent [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) (n : ℕ) (θ : ℝ) (x : X) :
    AEStronglyMeasurable (fun t : ℝ ↦ t ^ ((n : ℝ) * θ) * psiResolvent T ω n x t)
      TauCeti.multHaar :=
  ContinuousOn.aestronglyMeasurable_multHaar <|
    (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht)).mul
      (continuousOn_psiResolvent T hT n x)

end PsiResolvent

/-! ### 3. Forward and Reverse $K$-Functional Bounds -/

section RayHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X]
  [IsScalarTower ℝ ℍᵐᵒᵖ X]

private lemma norm_iteratedMul_ray_apply_le (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) (k m : ℕ) (hkm : k ≤ 2 * m) {t : ℝ} (ht : 0 < t) (y : X) :
    ‖iteratedMulSResolventOp T (rayPointCanonical t ω) k m y‖ ≤
      ((1 + 3 * M) ^ m / t ^ (2 * m - k)) * ‖y‖ := by
  have hle := norm_iteratedMulSResolventOp_le T hT hkm (rayPointCanonical_mem_sRay ht ω)
  rw [norm_rayPointCanonical ht.le ω] at hle
  exact (le_opNorm _ y).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg y))

private lemma pow_mul_norm_iteratedMul_decomp_le [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n k m : ℕ} (hnk : n ≤ k) (hkm : k ≤ 2 * m)
    {t : ℝ} (ht : 0 < t) (a : X) (b : DomainPowSpace T n) :
    t ^ (2 * m - k) * ‖iteratedMulSResolventOp T (rayPointCanonical t ω) k m (a + b.val)‖ ≤
      (1 + 3 * M) ^ m * (‖a‖ + (1 / t ^ n) * ‖b‖) := by
  let _ : CompleteSpace (DomainPowSpace T 1) := hT.closed
  have hM0 := hT.const_nonneg
  let s := rayPointCanonical t ω
  have hs_res := hT.ray_subset (rayPointCanonical_mem_sRay ht ω)
  have ha : t ^ (2 * m - k) * ‖iteratedMulSResolventOp T s k m a‖ ≤ (1 + 3 * M) ^ m * ‖a‖ :=
    (mul_le_mul_of_nonneg_left (norm_iteratedMul_ray_apply_le T hT k m hkm ht a)
      (by positivity : 0 ≤ t ^ (2 * m - k))).trans_eq (by field_simp [ht.ne'])
  have hb : t ^ (2 * m - k) * ‖iteratedMulSResolventOp T s k m b.val‖ ≤
      (1 + 3 * M) ^ m * ((1 / t ^ n) * ‖b‖) := by
    have hrew : iteratedMulSResolventOp T s k m b.val =
        iteratedMulSResolventOp T s (k - n) m b.evalOp :=
      (iteratedMulSResolventOp_apply_of_mem_domainPow hs_res hnk hkm b.mem_domainPow).trans
        (congrArg (iteratedMulSResolventOp T s (k - n) m) (iteratedOp_congr rfl rfl))
    rw [hrew]
    have h1 := mul_le_mul_of_nonneg_left
      (norm_iteratedMul_ray_apply_le T hT (k - n) m (by omega) ht b.evalOp)
      (by positivity : 0 ≤ t ^ (2 * m - k))
    rw [show 2 * m - (k - n) = (2 * m - k) + n by omega, pow_add] at h1
    have h2 : t ^ (2 * m - k) * (((1 + 3 * M) ^ m / (t ^ (2 * m - k) * t ^ n)) * ‖b.evalOp‖) =
        ((1 + 3 * M) ^ m * (1 / t ^ n)) * ‖b.evalOp‖ := by field_simp [ht.ne']
    exact (h1.trans_eq h2).trans
      ((mul_le_mul_of_nonneg_left b.norm_evalOp_le (by positivity)).trans_eq (by ring))
  rw [map_add]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (by positivity : 0 ≤ t ^ (2 * m - k))).trans (by linarith)

private lemma trinomial_ray_coeff_le {t : ℝ} (ht : 0 ≤ t) (ω : ℝ) (p : ℕ × ℕ × ℕ) :
    |(trinomialCoeff p : ℝ) * (-2 * (rayPointCanonical t ω).re) ^ p.2.1 *
        (‖rayPointCanonical t ω‖ ^ 2) ^ p.2.2| ≤
      (trinomialCoeff p : ℝ) * (2 : ℝ) ^ p.2.1 * t ^ (p.2.1 + 2 * p.2.2) := by
  rw [re_rayPointCanonical, norm_rayPointCanonical ht ω]
  have hcos : |-2 * (t * Real.cos ω)| ≤ 2 * t := by
    rw [abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht (Real.abs_cos_le_one ω)) zero_le_two
  rw [abs_mul, abs_mul, Nat.abs_cast, abs_pow, abs_pow, abs_of_nonneg (sq_nonneg t)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hcos p.2.1) (Nat.cast_nonneg _)) (by positivity)).trans_eq ?_
  rw [mul_pow, ← pow_mul, pow_add]; ring

private lemma iteratedMul_split_apply [CompleteSpace X] {T : X →ₗ.[ℍᵐᵒᵖ] X}
    [CompleteSpace (DomainPowSpace T 1)] {s : ℍ} (hs : s ∈ sResolventSetOp T)
    {k m n₁ m₁ n₂ m₂ : ℕ} (hk : n₁ + n₂ = k) (hm : m₁ + m₂ = m)
    (h₁ : n₁ ≤ 2 * m₁) (h₂ : n₂ ≤ 2 * m₂) (x : X) :
    iteratedMulSResolventOp T s k m x =
      iteratedMulSResolventOp T s n₁ m₁ (iteratedMulSResolventOp T s n₂ m₂ x) := by
  subst hk; subst hm; exact DFunLike.congr_fun (iteratedMulSResolventOp_add hs h₁ h₂) x

private lemma pow_mul_norm_iteratedMul_ray_le_psi [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n k : ℕ} (hnk : n ≤ k) (hk2 : k ≤ 2 * n)
    {t : ℝ} (ht : 0 < t) (x : X) :
    t ^ (2 * n - k) * ‖iteratedMulSResolventOp T (rayPointCanonical t ω) k n x‖ ≤
      (1 + 3 * M) ^ (n / 2) * psiResolvent T ω n x t := by
  let _ : CompleteSpace (DomainPowSpace T 1) := hT.closed
  have hM0 := hT.const_nonneg
  let s := rayPointCanonical t ω
  have hs_res := hT.ray_subset (rayPointCanonical_mem_sRay ht ω)
  by_cases hn : Even n
  · obtain ⟨m, hm⟩ := hn
    have hsub : k - n ≤ 2 * (n / 2) := by omega
    rw [iteratedMul_split_apply hs_res (show (k - n) + n = k by omega)
      (show (n / 2) + (n / 2) = n by omega) hsub (by omega) x, psiResolvent_of_even T ω ⟨m, hm⟩]
    have hle := mul_le_mul_of_nonneg_left (norm_iteratedMul_ray_apply_le T hT (k - n)
      (n / 2) hsub ht (iteratedMulSResolventOp T s n (n / 2) x))
      (by positivity : 0 ≤ t ^ (2 * n - k))
    rw [show 2 * (n / 2) - (k - n) = 2 * n - k by omega] at hle
    exact hle.trans_eq (by dsimp only [s]; field_simp [ht.ne'])
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hn
    let d := (n + 1) / 2
    rw [psiResolvent_of_not_even T ω hn]
    by_cases heq : k = n
    · rw [iteratedMul_split_apply hs_res (show 0 + n = k by omega)
        (show (n / 2) + d = n by omega) (Nat.zero_le _) (by omega) x]
      have hle := mul_le_mul_of_nonneg_left (norm_iteratedMul_ray_apply_le T hT 0 (n / 2)
        (Nat.zero_le _) ht (iteratedMulSResolventOp T s n d x))
        (by positivity : 0 ≤ t ^ (2 * n - k))
      rw [Nat.sub_zero] at hle
      have hsimp : t ^ (2 * n - k) * (((1 + 3 * M) ^ (n / 2) / t ^ (2 * (n / 2))) *
            ‖iteratedMulSResolventOp T s n d x‖) =
          (1 + 3 * M) ^ (n / 2) * (t * ‖iteratedMulSResolventOp T s n d x‖) := by
        rw [show 2 * n - k = (2 * (n / 2)) + 1 by omega, pow_succ]; field_simp [ht.ne']
      exact (hle.trans_eq hsimp).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (norm_nonneg _)) (by positivity))
    · have hsub : k - (n + 1) ≤ 2 * (n / 2) := by omega
      rw [iteratedMul_split_apply hs_res (show (k - (n + 1)) + (n + 1) = k by omega)
        (show (n / 2) + d = n by omega) hsub (by omega) x]
      have hle := mul_le_mul_of_nonneg_left (norm_iteratedMul_ray_apply_le T hT (k - (n + 1))
        (n / 2) hsub ht (iteratedMulSResolventOp T s (n + 1) d x))
        (by positivity : 0 ≤ t ^ (2 * n - k))
      rw [show 2 * (n / 2) - (k - (n + 1)) = 2 * n - k by omega] at hle
      have hsimp : t ^ (2 * n - k) * (((1 + 3 * M) ^ (n / 2) / t ^ (2 * n - k)) *
            ‖iteratedMulSResolventOp T s (n + 1) d x‖) =
          (1 + 3 * M) ^ (n / 2) * ‖iteratedMulSResolventOp T s (n + 1) d x‖ := by
        field_simp [ht.ne']
      exact (hle.trans_eq hsimp).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (by positivity)) (by positivity))

end RayHelpers

section KFunctionalBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X]
  [NormSMulClass ℍᵐᵒᵖ X] [IsScalarTower ℝ ℍᵐᵒᵖ X]

/-- Forward $K$-functional estimate: $\psi_x(t) \le 2 (1 + 3M)^{\lceil n/2 \rceil} K(1/t^n, x)$. -/
theorem psiResolvent_le_kFunctional [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) (n : ℕ) {t : ℝ} (ht : 0 < t) (x : X) :
    psiResolvent T ω n x t ≤ 2 * (1 + 3 * M) ^ ((n + 1) / 2) *
      (domainPowOrigCouple T n).kFunctional (1 / t ^ n) ((domainPowOrigCouple T n).fstToSum x) := by
  have hM0 := hT.const_nonneg
  let d := (n + 1) / 2
  set K : ℝ := 2 * (1 + 3 * M) ^ d
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  rw [← div_le_iff₀' hK_pos, (domainPowOrigCouple T n).kFunctional_def,
    (domainPowOrigCouple T n).fstToSum_apply,
    TauCeti.CompatibleCouple.le_kFunctional_iff (by positivity)]
  intro a b hab
  rw [div_le_iff₀' hK_pos, ← (domainPowOrigCouple_realFst_add_snd_eq_iff T n a b x).mp hab]
  by_cases hn : Even n
  · obtain ⟨m, hm⟩ := hn
    rw [psiResolvent_of_even T ω ⟨m, hm⟩, show n / 2 = d by omega]
    have h := pow_mul_norm_iteratedMul_decomp_le T hT (le_refl n) (by omega : n ≤ 2 * d) ht a b
    rw [show 2 * d - n = 0 by omega, pow_zero, one_mul] at h
    dsimp only [K]; linarith [show 0 ≤ (1 + 3 * M) ^ d * (‖a‖ + (1 / t ^ n) * ‖b‖) by positivity]
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hn
    rw [psiResolvent_of_not_even T ω hn]
    have h1 := pow_mul_norm_iteratedMul_decomp_le T hT (by omega) (by omega : n + 1 ≤ 2 * d) ht a b
    have h2 := pow_mul_norm_iteratedMul_decomp_le T hT (le_refl n) (by omega : n ≤ 2 * d) ht a b
    rw [show 2 * d - (n + 1) = 0 by omega, pow_zero, one_mul] at h1
    rw [show 2 * d - n = 1 by omega, pow_one] at h2
    dsimp only [K, d] at h1 h2 ⊢; linarith

/-- Endpoint bound $K(1/t^n, x) \le \|x\|$ in $(X, D(T^n))$ for $t > 0$ ($a = x$, $b = 0$). -/
theorem kFunctional_inv_pow_le_norm (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ) {t : ℝ} (ht : 0 < t) (x : X) :
    (domainPowOrigCouple T n).kFunctional (1 / t ^ n) ((domainPowOrigCouple T n).fstToSum x) ≤
      ‖x‖ := (domainPowOrigCouple T n).realCouple.kFunctional_fstToSum_le (by positivity) x

/-- Reverse $K$-functional bound via trinomial resolvent decomposition: for every $t > 0$,
$K(1/t^n, x) \le 4^n (1 + 3M)^{\lfloor n/2 \rfloor} \psi_x(t) + 4^n (1 + 3M)^n \|x\| / t^n$. -/
theorem kFunctional_inv_pow_le_psiResolvent [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) (n : ℕ) {t : ℝ} (ht : 0 < t) (x : X) :
    (domainPowOrigCouple T n).kFunctional (1 / t ^ n) ((domainPowOrigCouple T n).fstToSum x) ≤
      (4 : ℝ) ^ n * (1 + 3 * M) ^ (n / 2) * psiResolvent T ω n x t +
        (4 : ℝ) ^ n * (1 + 3 * M) ^ n * (‖x‖ / t ^ n) := by
  let _ : CompleteSpace (DomainPowSpace T 1) := hT.closed
  have hM0 := hT.const_nonneg
  let s := rayPointCanonical t ω
  have hs_res := hT.ray_subset (rayPointCanonical_mem_sRay ht ω)
  let c : ℕ × ℕ × ℕ → ℝ := fun p ↦ (trinomialCoeff p : ℝ) * (-2 * s.re) ^ p.2.1 * (‖s‖ ^ 2) ^ p.2.2
  let w : ℕ × ℕ × ℕ → ℝ := fun p ↦ (trinomialCoeff p : ℝ) * (2 : ℝ) ^ p.2.1
  let term : ℕ × ℕ × ℕ → X := fun p ↦ c p • iteratedMulSResolventOp T s (2 * p.1 + p.2.1) n x
  let S_hi := {p ∈ trinomialIndices n | n ≤ 2 * p.1 + p.2.1}
  let S_lo := {p ∈ trinomialIndices n | ¬ n ≤ 2 * p.1 + p.2.1}
  have hlo_mem : ∀ p ∈ S_lo,
      iteratedMulSResolventOp T s (2 * p.1 + p.2.1) n x ∈ T.domainPow n := by
    rintro ⟨α, β, γ⟩ hp
    have hsum : α + β + γ = n := mem_trinomialIndices.mp (Finset.mem_filter.mp hp).1
    have hlt : ¬ n ≤ 2 * α + β := (Finset.mem_filter.mp hp).2
    exact iteratedMulSResolventOp_mem_domainPow hs_res (by omega : n + (2 * α + β) ≤ 2 * n) x
  let a : X := ∑ p ∈ S_hi, term p
  let b : DomainPowSpace T n := ∑ p ∈ S_lo.attach,
    c p.1 • DomainPowSpace.ofMem _ (hlo_mem p.1 p.2)
  have hb_val : b.val = ∑ p ∈ S_lo, term p := by
    change toRealCLM (DomainPowSpace.valCLM T n) b = _; rw [map_sum]
    simpa only [term, toRealCLM_apply, DomainPowSpace.valCLM_apply, DomainSpace.val_smul_real,
      DomainPowSpace.val_ofMem] using Finset.sum_attach S_lo term
  have hab_x : a + b.val = x := hb_val ▸
    (Finset.sum_filter_add_sum_filter_not (trinomialIndices n)
      (fun p : ℕ × ℕ × ℕ ↦ n ≤ 2 * p.1 + p.2.1) term).trans
      (apply_eq_sum_trinomial_iteratedMulSResolventOp hs_res n x).symm
  have hdecomp := (domainPowOrigCouple_realFst_add_snd_eq_iff T n a b x).mpr hab_x
  set P : ℝ := (1 + 3 * M) ^ (n / 2) * psiResolvent T ω n x t
  set Q : ℝ := (1 + 3 * M) ^ n * (‖x‖ / t ^ n)
  have ha_le : ‖a‖ ≤ ∑ p ∈ S_hi, w p * P := by
    refine (norm_sum_le S_hi term).trans (Finset.sum_le_sum fun ⟨α, β, γ⟩ hp ↦ ?_)
    have hsum : α + β + γ = n := mem_trinomialIndices.mp (Finset.mem_filter.mp hp).1
    have hhi : n ≤ 2 * α + β := (Finset.mem_filter.mp hp).2
    dsimp only [term, w, P]; rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (trinomial_ray_coeff_le ht.le ω (α, β, γ))
      (norm_nonneg _)).trans ?_
    rw [mul_assoc, show β + 2 * γ = 2 * n - (2 * α + β) by omega]
    exact mul_le_mul_of_nonneg_left
      (pow_mul_norm_iteratedMul_ray_le_psi T hT hhi (by omega) ht x) (by positivity)
  have hb_le : (1 / t ^ n) * ‖b‖ ≤ (∑ p ∈ S_lo, w p * P) + (∑ p ∈ S_lo, w p * Q) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_attach S_lo (fun p ↦ w p * P + w p * Q)]
    refine ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans_eq
      (Finset.mul_sum _ _ _)).trans (Finset.sum_le_sum fun ⟨⟨α, β, γ⟩, hp⟩ _ ↦ ?_)
    have hsum : α + β + γ = n := mem_trinomialIndices.mp (Finset.mem_filter.mp hp).1
    have hlt : ¬ n ≤ 2 * α + β := (Finset.mem_filter.mp hp).2
    let u₀ : DomainPowSpace T n := DomainPowSpace.ofMem _ (hlo_mem (α, β, γ) hp)
    have heval : ‖iteratedOp T n u₀.toSubtype‖ =
        ‖iteratedMulSResolventOp T s (n + (2 * α + β)) n x‖ :=
      congrArg norm ((iteratedOp_congr (x₁ := u₀.val) rfl
        (DomainPowSpace.val_ofMem (T := T) (n := n) _ (hlo_mem (α, β, γ) hp))).trans
        (iteratedOp_iteratedMulSResolventOp hs_res (by omega : n + (2 * α + β) ≤ 2 * n) x))
    rw [norm_smul, Real.norm_eq_abs, DomainSpace.norm_def, DomainPowSpace.val_ofMem, heval]
    have hc_le := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (trinomial_ray_coeff_le ht.le ω (α, β, γ))
      (add_nonneg (norm_nonneg (iteratedMulSResolventOp T s (2 * α + β) n x))
        (norm_nonneg (iteratedMulSResolventOp T s (n + (2 * α + β)) n x))))
      (by positivity : 0 ≤ 1 / t ^ n)
    have hnv := norm_iteratedMul_ray_apply_le T hT (2 * α + β) n (by omega) ht x
    rw [show 2 * n - (2 * α + β) = β + 2 * γ by omega] at hnv
    have h1 : (1 / t ^ n) * (w (α, β, γ) * t ^ (β + 2 * γ) *
          ‖iteratedMulSResolventOp T s (2 * α + β) n x‖) ≤ w (α, β, γ) * Q :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnv
        (by dsimp only [w]; positivity)) (by positivity)).trans_eq
        (by dsimp only [w, Q]; field_simp [ht.ne'])
    have h2 : (1 / t ^ n) * (w (α, β, γ) * t ^ (β + 2 * γ) *
          ‖iteratedMulSResolventOp T s (n + (2 * α + β)) n x‖) ≤ w (α, β, γ) * P := by
      have heq : (1 / t ^ n) * (w (α, β, γ) * t ^ (β + 2 * γ) *
            ‖iteratedMulSResolventOp T s (n + (2 * α + β)) n x‖) =
          w (α, β, γ) * (t ^ (2 * n - (n + (2 * α + β))) *
            ‖iteratedMulSResolventOp T s (n + (2 * α + β)) n x‖) := by
        rw [show β + 2 * γ = n + (2 * n - (n + (2 * α + β))) by omega, pow_add]
        field_simp [ht.ne']
      exact heq ▸ mul_le_mul_of_nonneg_left
        (pow_mul_norm_iteratedMul_ray_le_psi T hT (by omega) (by omega) ht x)
        (by dsimp only [w]; positivity)
    dsimp only [w] at hc_le h1 h2 ⊢; linarith
  have hsum_P : (∑ p ∈ S_hi, w p * P) + (∑ p ∈ S_lo, w p * P) = (4 : ℝ) ^ n * P := by
    rw [Finset.sum_filter_add_sum_filter_not, ← Finset.sum_mul]
    dsimp only [w]; rw [sum_trinomialCoeff_two_pow]
  have hsum_Q : (∑ p ∈ S_lo, w p * Q) ≤ (4 : ℝ) ^ n * Q := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun p _ _ ↦ ?_).trans_eq ?_
    · dsimp only [w, Q]; positivity
    · rw [← Finset.sum_mul]; dsimp only [w]; rw [sum_trinomialCoeff_two_pow]
  refine (TauCeti.CompatibleCouple.kFunctional_le (by positivity) hdecomp).trans ?_
  dsimp only [P, Q] at hsum_P hsum_Q ⊢; linarith [ha_le, hb_le, hsum_P, hsum_Q]

end KFunctionalBounds

/-! ### 4. Main Representation and Equivalent Norm for $(X, D(T^n))_{\theta, p}$ -/

section ResolventStarNormBasic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X]
  [IsScalarTower ℝ ℍᵐᵒᵖ X]

/-- Resolvent interpolation norm $\|x\|_{\theta, p}^* := \|x\| + \|t^{n\theta}\psi_x\|_{L^p_*}$. -/
def resolventStarNorm (T : X →ₗ.[ℍᵐᵒᵖ] X) (ω : ℝ) (n : ℕ) (θ : ℝ) (p : ℝ≥0∞) (x : X) : ℝ :=
  ‖x‖ + (eLpNorm (fun t : ℝ ↦ t ^ ((n : ℝ) * θ) * psiResolvent T ω n x t) p TauCeti.multHaar).toReal

theorem resolventStarNorm_def (T : X →ₗ.[ℍᵐᵒᵖ] X) (ω : ℝ) (n : ℕ) (θ : ℝ) (p : ℝ≥0∞) (x : X) :
    resolventStarNorm T ω n θ p x = ‖x‖ +
      (eLpNorm (fun t : ℝ ↦ t ^ ((n : ℝ) * θ) * psiResolvent T ω n x t)
        p TauCeti.multHaar).toReal := rfl
theorem resolventStarNorm_nonneg (T : X →ₗ.[ℍᵐᵒᵖ] X) (ω : ℝ) (n : ℕ) (θ : ℝ) (p : ℝ≥0∞) (x : X) :
    0 ≤ resolventStarNorm T ω n θ p x := by rw [resolventStarNorm_def]; positivity
theorem norm_le_resolventStarNorm (T : X →ₗ.[ℍᵐᵒᵖ] X) (ω : ℝ) (n : ℕ) (θ : ℝ) (p : ℝ≥0∞) (x : X) :
    ‖x‖ ≤ resolventStarNorm T ω n θ p x := le_add_of_nonneg_right ENNReal.toReal_nonneg
@[simp, grind =] theorem resolventStarNorm_zero (T : X →ₗ.[ℍᵐᵒᵖ] X) (ω : ℝ) (n : ℕ) (θ : ℝ)
    (p : ℝ≥0∞) : resolventStarNorm T ω n θ p 0 = 0 := by simp [resolventStarNorm]

end ResolventStarNormBasic

section MainCharacterization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X]
  [NormSMulClass ℍᵐᵒᵖ X] [IsScalarTower ℝ ℍᵐᵒᵖ X]

/-- Right quaternionic scalar homogeneity of `resolventStarNorm`. -/
@[simp, grind =] theorem resolventStarNorm_op_smul (T : X →ₗ.[ℍᵐᵒᵖ] X) (ω : ℝ) (n : ℕ) (θ : ℝ)
    (p : ℝ≥0∞) (x : X) (s : ℍ) :
    resolventStarNorm T ω n θ p (x <• s) = resolventStarNorm T ω n θ p x * ‖s‖ := by
  have heq : (fun t : ℝ ↦ t ^ ((n : ℝ) * θ) * psiResolvent T ω n (x <• s) t) =
      ‖s‖ • fun t : ℝ ↦ t ^ ((n : ℝ) * θ) * psiResolvent T ω n x t := by
    ext t; simp only [psiResolvent_op_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [resolventStarNorm_def, resolventStarNorm_def, norm_op_smul, heq, eLpNorm_const_smul,
    eNorm_norm, ENNReal.toReal_mul, toReal_eNorm]; ring

/-- Change-of-variables identity on $L^p_*(0, \infty)$ ($n \ge 1$, $p \in [1, \infty]$). -/
theorem kMethodENorm_fstToSum_eq (T : X →ₗ.[ℍᵐᵒᵖ] X) {n : ℕ} (hn : 1 ≤ n) (θ : ℝ)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (x : X) :
    (domainPowOrigCouple T n).realCouple.kMethodENorm θ p
        ((domainPowOrigCouple T n).realCouple.fstToSum x) =
      ENNReal.ofReal ((n : ℝ) ^ p.toReal⁻¹) * eLpNorm (fun t : ℝ ↦ t ^ ((n : ℝ) * θ) *
        (domainPowOrigCouple T n).kFunctional (1 / t ^ n)
          ((domainPowOrigCouple T n).fstToSum x)) p TauCeti.multHaar := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [TauCeti.CompatibleCouple.kMethodENorm_def,
    eLpNorm_multHaar_eq_rpow_comp (neg_ne_zero.mpr hn_pos.ne') (zero_lt_one.trans_le hp.out).ne',
    abs_neg, abs_of_pos hn_pos]
  congr 1; refine eLpNorm_congr_ae ?_
  filter_upwards [TauCeti.ae_pos_multHaar] with t ht
  rw [← Real.rpow_mul ht.le, neg_mul_neg, Real.rpow_neg ht.le, Real.rpow_natCast, one_div]; rfl

private lemma ofReal_rpow_inv_mul_cancel {n : ℕ} (hn : 1 ≤ n) (p : ℝ≥0∞) :
    ENNReal.ofReal ((n : ℝ) ^ (-p.toReal⁻¹)) * ENNReal.ofReal ((n : ℝ) ^ p.toReal⁻¹) = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hn_pos, neg_add_cancel,
    Real.rpow_zero, ENNReal.ofReal_one]

/-- Forward $L^p_*(0, \infty)$ bound via `kMethodENorm` ($n \ge 1$, $p \in [1, \infty]$). -/
theorem eLpNorm_rpow_mul_psiResolvent_le [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : X) :
    eLpNorm (fun t : ℝ ↦ t ^ ((n : ℝ) * θ) * psiResolvent T ω n x t) p TauCeti.multHaar ≤
      ENNReal.ofReal (2 * (1 + 3 * M) ^ ((n + 1) / 2) * (n : ℝ) ^ (-p.toReal⁻¹)) *
        (domainPowOrigCouple T n).realCouple.kMethodENorm θ p
          ((domainPowOrigCouple T n).realCouple.fstToSum x) := by
  let C := domainPowOrigCouple T n
  have hM0 := hT.const_nonneg
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set A : ℝ := 2 * (1 + 3 * M) ^ ((n + 1) / 2)
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  let g : ℝ → ℝ := fun t ↦ t ^ ((n : ℝ) * θ) * C.kFunctional (1 / t ^ n) (C.fstToSum x)
  have hmono : eLpNorm (fun t : ℝ ↦ t ^ ((n : ℝ) * θ) * psiResolvent T ω n x t)
        p TauCeti.multHaar ≤ eLpNorm (A • g) p TauCeti.multHaar := by
    refine eLpNorm_mono_ae_real (aestronglyMeasurable_rpow_mul_psiResolvent T hT n θ x) ?_
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    have hpsi0 := psiResolvent_nonneg T ω n x ht.le
    rw [Real.norm_of_nonneg (by positivity), Pi.smul_apply, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (psiResolvent_le_kFunctional T hT n ht x)
      (Real.rpow_nonneg ht.le _)).trans_eq (by dsimp only [g]; ring)
  refine hmono.trans_eq ?_
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hA0, kMethodENorm_fstToSum_eq T hn θ p x,
    ENNReal.ofReal_mul hA0]
  calc ENNReal.ofReal A * eLpNorm g p TauCeti.multHaar
      = ENNReal.ofReal A * (ENNReal.ofReal ((n : ℝ) ^ (-p.toReal⁻¹)) *
          ENNReal.ofReal ((n : ℝ) ^ p.toReal⁻¹)) * eLpNorm g p TauCeti.multHaar := by
          rw [ofReal_rpow_inv_mul_cancel hn p, mul_one]
    _ = (ENNReal.ofReal A * ENNReal.ofReal ((n : ℝ) ^ (-p.toReal⁻¹))) *
          (ENNReal.ofReal ((n : ℝ) ^ p.toReal⁻¹) * eLpNorm g p TauCeti.multHaar) := by ring

/-- Reverse $L^p_*(0, \infty)$ bound on `kMethodENorm θ p (fstToSum x)` ($n \ge 1$). -/
theorem kMethodENorm_fstToSum_le [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)]
    (x : X) :
    (domainPowOrigCouple T n).realCouple.kMethodENorm θ p
        ((domainPowOrigCouple T n).realCouple.fstToSum x) ≤
      ENNReal.ofReal ((n : ℝ) ^ p.toReal⁻¹ * ((4 : ℝ) ^ n * (1 + 3 * M) ^ (n / 2))) *
        eLpNorm (fun t : ℝ ↦ t ^ ((n : ℝ) * θ) * psiResolvent T ω n x t) p TauCeti.multHaar +
      ENNReal.ofReal ((4 : ℝ) ^ n * (1 + 3 * M) ^ n * ‖x‖) *
        TauCeti.CompatibleCouple.kMethodConst θ p := by
  let C := domainPowOrigCouple T n
  have hM0 := hT.const_nonneg
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set M₁ : ℝ := (4 : ℝ) ^ n * (1 + 3 * M) ^ (n / 2)
  set M₂ : ℝ := (4 : ℝ) ^ n * (1 + 3 * M) ^ n
  have hM₁0 : 0 ≤ M₁ := by dsimp only [M₁]; positivity
  have hM₂_one : 1 ≤ M₂ := by
    dsimp only [M₂]
    nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := n),
      one_le_pow₀ (by linarith : 1 ≤ 1 + 3 * M) (n := n)]
  let ψTerm : ℝ → ℝ := fun t ↦ t ^ ((n : ℝ) * θ) * psiResolvent T ω n x t
  let φTerm : ℝ → ℝ := fun t ↦ (t ^ (-(n : ℝ))) ^ (-θ) * min 1 (t ^ (-(n : ℝ)))
  have hk_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ ((n : ℝ) * θ) * C.kFunctional (1 / t ^ n) (C.fstToSum x))
      TauCeti.multHaar := ContinuousOn.aestronglyMeasurable_multHaar <|
    (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht)).mul <|
      (TauCeti.CompatibleCouple.continuousOn_kFunctional (C.realCouple.fstToSum x)).comp
        (continuousOn_const.div (continuousOn_id.pow n) fun _ ht ↦ pow_ne_zero n (ne_of_gt ht))
        fun _ ht ↦ div_pos one_pos (pow_pos ht n)
  have hpt : eLpNorm (fun t : ℝ ↦ t ^ ((n : ℝ) * θ) * C.kFunctional (1 / t ^ n) (C.fstToSum x))
        p TauCeti.multHaar ≤ eLpNorm (M₁ • ψTerm + (M₂ * ‖x‖) • φTerm) p TauCeti.multHaar := by
    refine eLpNorm_mono_ae_real hk_meas ?_
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    have hk0 : 0 ≤ C.kFunctional (1 / t ^ n) (C.fstToSum x) :=
      TauCeti.CompatibleCouple.kFunctional_nonneg (by positivity)
    have hpsi0 := psiResolvent_nonneg T ω n x ht.le
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    have hφ_simp : φTerm t = t ^ ((n : ℝ) * θ) * min 1 (1 / t ^ n) := by
      dsimp only [φTerm]
      rw [← Real.rpow_mul ht.le, neg_mul_neg, Real.rpow_neg ht.le, Real.rpow_natCast, one_div]
    rw [hφ_simp]
    rcases le_total t 1 with ht1 | ht1
    · rw [(min_eq_left_iff.mpr ((one_le_div (pow_pos ht n)).mpr (pow_le_one₀ ht.le ht1))), mul_one]
      linarith [mul_le_mul_of_nonneg_left (kFunctional_inv_pow_le_norm T n ht x)
          (Real.rpow_nonneg ht.le ((n : ℝ) * θ)),
        mul_le_mul_of_nonneg_right hM₂_one
          (mul_nonneg (norm_nonneg x) (Real.rpow_nonneg ht.le ((n : ℝ) * θ))),
        mul_nonneg hM₁0 (mul_nonneg (Real.rpow_nonneg ht.le ((n : ℝ) * θ)) hpsi0)]
    · rw [min_eq_right_iff.mpr ((div_le_one (pow_pos ht n)).mpr (one_le_pow₀ ht1))]
      exact (mul_le_mul_of_nonneg_left (kFunctional_inv_pow_le_psiResolvent T hT n ht x)
        (Real.rpow_nonneg ht.le ((n : ℝ) * θ))).trans_eq (by dsimp only [ψTerm, M₁, M₂]; ring)
  have hφ_norm : ENNReal.ofReal ((n : ℝ) ^ p.toReal⁻¹) * eLpNorm φTerm p TauCeti.multHaar =
      TauCeti.CompatibleCouple.kMethodConst θ p := by
    rw [TauCeti.CompatibleCouple.kMethodConst_def,
      eLpNorm_multHaar_eq_rpow_comp (neg_ne_zero.mpr hn_pos.ne')
        (zero_lt_one.trans_le hp.out).ne' (fun s : ℝ ↦ s ^ (-θ) * min 1 s),
      abs_neg, abs_of_pos hn_pos]
  rw [kMethodENorm_fstToSum_eq T hn θ p x]
  refine (mul_le_mul_right (hpt.trans (eLpNorm_add_le hp.out)) _).trans_eq ?_
  rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_of_nonneg hM₁0,
    Real.eNorm_of_nonneg (by positivity : 0 ≤ M₂ * ‖x‖), mul_add, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [mul_left_comm, hφ_norm]

/-- **Resolvent characterization of $(X, D(T^n))_{\theta, p}$ (`eLpNorm` form).** -/
theorem mem_range_domainPowOrigInterp_iff_eLpNorm_lt_top [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X)
    {ω M : ℝ} (hT : IsMinimalGrowthOp T ω M) {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (p : ℝ≥0∞) [Fact (1 ≤ p)] {x : X} :
    x ∈ Set.range ((domainPowOrigCouple T n).sumSpaceEmbed ∘ (domainPowOrigCouple T n).toSum θ p) ↔
      eLpNorm (fun t : ℝ ↦ t ^ ((n : ℝ) * θ) * psiResolvent T ω n x t) p TauCeti.multHaar < ∞ := by
  rw [mem_range_domainPowOrigInterp_iff_kMethodENorm_lt_top]
  refine ⟨fun hx ↦ (eLpNorm_rpow_mul_psiResolvent_le T hT hn θ p x).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx),
    fun hfin ↦ (kMethodENorm_fstToSum_le T hT hn θ p x).trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin,
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top
         (TauCeti.CompatibleCouple.kMethodConst_lt_top hθ p)⟩)⟩

/-- **Resolvent characterization of $(X, D(T^n))_{\theta, p}$ (`MemLp` form).** -/
theorem mem_range_domainPowOrigInterp_iff_memLp [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {x : X} :
    x ∈ Set.range ((domainPowOrigCouple T n).sumSpaceEmbed ∘ (domainPowOrigCouple T n).toSum θ p) ↔
      MemLp (fun t : ℝ ↦ t ^ ((n : ℝ) * θ) * psiResolvent T ω n x t) p TauCeti.multHaar :=
  (mem_range_domainPowOrigInterp_iff_eLpNorm_lt_top T hT hn hθ p).trans memLp_iff.symm

/-- Explicit upper bound $\|x\|_{\theta, p}^* \le c_2 \|u\|_{\theta, p}$ on
$(X, D(T^n))_{\theta, p}$. -/
theorem resolventStarNorm_le_mul_norm [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : (domainPowOrigCouple T n).InterpSpace θ p) :
    resolventStarNorm T ω n θ p
        ((domainPowOrigCouple T n).sumSpaceEmbed ((domainPowOrigCouple T n).toSum θ p u)) ≤
      ((TauCeti.CompatibleCouple.kMethodConst θ p).toReal⁻¹ +
        2 * (1 + 3 * M) ^ ((n + 1) / 2) * (n : ℝ) ^ (-p.toReal⁻¹)) * ‖u‖ := by
  let C := domainPowOrigCouple T n
  have hM0 := hT.const_nonneg
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set x : X := C.sumSpaceEmbed (C.toSum θ p u)
  have hfst : C.realCouple.fstToSum x = TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u := by
    rw [← C.fstToSum_apply, domainPowOrigCouple_fstToSum_sumSpaceEmbed, C.toSum_apply]
  have hx_le : ‖x‖ ≤ (TauCeti.CompatibleCouple.kMethodConst θ p).toReal⁻¹ * ‖u‖ := by
    rw [show ‖x‖ = ‖TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u‖ by
      rw [norm_domainPowOrigCouple_sumSpaceEmbed T n, C.toSum_apply]]
    exact TauCeti.CompatibleCouple.KMethodSpace.norm_toSumₗ_le u
  set B : ℝ := 2 * (1 + 3 * M) ^ ((n + 1) / 2) * (n : ℝ) ^ (-p.toReal⁻¹)
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have he_le := (eLpNorm_rpow_mul_psiResolvent_le T hT hn θ p x).trans_eq (by
    rw [hfst, ← TauCeti.CompatibleCouple.KMethodSpace.ofReal_norm u, ← ENNReal.ofReal_mul hB0])
  rw [resolventStarNorm_def, add_mul]
  exact add_le_add hx_le (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hB0 (norm_nonneg u)) he_le)

/-- Explicit upper bound $\|u\|_{\theta, p} \le K_1 \|x\|_{\theta, p}^*$ on
$(X, D(T^n))_{\theta, p}$. -/
theorem norm_le_mul_resolventStarNorm [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : (domainPowOrigCouple T n).InterpSpace θ p) :
    ‖u‖ ≤ max ((n : ℝ) ^ p.toReal⁻¹ * ((4 : ℝ) ^ n * (1 + 3 * M) ^ (n / 2)))
        ((4 : ℝ) ^ n * (1 + 3 * M) ^ n * (TauCeti.CompatibleCouple.kMethodConst θ p).toReal) *
      resolventStarNorm T ω n θ p
        ((domainPowOrigCouple T n).sumSpaceEmbed ((domainPowOrigCouple T n).toSum θ p u)) := by
  let C := domainPowOrigCouple T n
  have hM0 := hT.const_nonneg
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set x : X := C.sumSpaceEmbed (C.toSum θ p u)
  have hfst : C.realCouple.fstToSum x = TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u := by
    rw [← C.fstToSum_apply, domainPowOrigCouple_fstToSum_sumSpaceEmbed, C.toSum_apply]
  have he_fin := (mem_range_domainPowOrigInterp_iff_eLpNorm_lt_top T hT hn hθ p (x := x)).mp
    ⟨u, rfl⟩
  have hk_fin := TauCeti.CompatibleCouple.kMethodConst_lt_top hθ p
  set A₁ : ℝ := (n : ℝ) ^ p.toReal⁻¹ * ((4 : ℝ) ^ n * (1 + 3 * M) ^ (n / 2))
  set A₂ : ℝ := (4 : ℝ) ^ n * (1 + 3 * M) ^ n * (TauCeti.CompatibleCouple.kMethodConst θ p).toReal
  set I_psi : ℝ := (eLpNorm (fun t : ℝ ↦ t ^ ((n : ℝ) * θ) * psiResolvent T ω n x t)
    p TauCeti.multHaar).toReal
  have hA₁0 : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have hA₂0 : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  have hle_enn : ENNReal.ofReal ‖u‖ ≤ ENNReal.ofReal (A₁ * I_psi + A₂ * ‖x‖) := by
    rw [TauCeti.CompatibleCouple.KMethodSpace.ofReal_norm u, ← hfst]
    refine (kMethodENorm_fstToSum_le T hT hn θ p x).trans_eq ?_
    rw [← ENNReal.ofReal_toReal he_fin.ne, ← ENNReal.ofReal_toReal hk_fin.ne,
      ← ENNReal.ofReal_mul hA₁0,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (4 : ℝ) ^ n * (1 + 3 * M) ^ n * ‖x‖),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; dsimp only [A₁, A₂, I_psi]; ring
  calc ‖u‖ ≤ A₁ * I_psi + A₂ * ‖x‖ := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
    _ ≤ max A₁ A₂ * I_psi + max A₁ A₂ * ‖x‖ := add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left A₁ A₂) ENNReal.toReal_nonneg)
          (mul_le_mul_of_nonneg_right (le_max_right A₁ A₂) (norm_nonneg x))
    _ = max A₁ A₂ * resolventStarNorm T ω n θ p x := by rw [resolventStarNorm_def]; ring

/-- **Norm equivalence between $\|\cdot\|_{\theta, p}$ and $\|\cdot\|_{\theta, p}^*$** ($n \ge 1$).
-/
theorem exists_norm_equiv_resolventStarNorm [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ u : (domainPowOrigCouple T n).InterpSpace θ p,
      c₁ * ‖u‖ ≤ resolventStarNorm T ω n θ p
        ((domainPowOrigCouple T n).sumSpaceEmbed ((domainPowOrigCouple T n).toSum θ p u)) ∧
      resolventStarNorm T ω n θ p
        ((domainPowOrigCouple T n).sumSpaceEmbed ((domainPowOrigCouple T n).toSum θ p u)) ≤
        c₂ * ‖u‖ := by
  have hM0 := hT.const_nonneg
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : 0 < (TauCeti.CompatibleCouple.kMethodConst θ p).toReal := ENNReal.toReal_pos
    (TauCeti.CompatibleCouple.kMethodConst_ne_zero θ (zero_lt_one.trans_le hp.out).ne')
    (TauCeti.CompatibleCouple.kMethodConst_lt_top hθ p).ne
  set K₁ : ℝ := max ((n : ℝ) ^ p.toReal⁻¹ * ((4 : ℝ) ^ n * (1 + 3 * M) ^ (n / 2)))
    ((4 : ℝ) ^ n * (1 + 3 * M) ^ n * (TauCeti.CompatibleCouple.kMethodConst θ p).toReal)
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set c₂ : ℝ := (TauCeti.CompatibleCouple.kMethodConst θ p).toReal⁻¹ +
    2 * (1 + 3 * M) ^ ((n + 1) / 2) * (n : ℝ) ^ (-p.toReal⁻¹)
  refine ⟨K₁⁻¹, inv_pos.mpr hK₁_pos, c₂, by dsimp only [c₂]; positivity, fun u ↦ ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ hK₁_pos]; exact norm_le_mul_resolventStarNorm T hT hn hθ p u
  · exact resolventStarNorm_le_mul_norm T hT hn θ p u

end MainCharacterization

/-! ### 5. Intended-Domain Non-Vacuity on $\ell^2(\mathbb{N}, \mathbb{H})$ -/

section NonVacuity

private lemma single_zero_mem_diagMultOp_domainPow (q : ℍ) :
    ∀ k : ℕ, lp.single (E := fun _ : ℕ ↦ ℍ) 2 0 q ∈ diagMultOp.domainPow k := by
  set v : QuatSeqL2 := lp.single (E := fun _ : ℕ ↦ ℍ) 2 0 q
  have hmul : (fun j : ℕ ↦ ((j : ℝ) + 1) • v j) = fun j : ℕ ↦ v j := funext fun j ↦ by
    rcases eq_or_ne j 0 with rfl | hj
    · rw [Nat.cast_zero, zero_add, one_smul]
    · rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℍ) 2 0 q hj, smul_zero]
  have hv1 : v ∈ diagMultOp.domain := by rw [mem_diagMultOp_domain, hmul]; exact lp.memℓp v
  have hTv : diagMultOp ⟨v, hv1⟩ = v :=
    lp.ext (funext fun j ↦ (diagMultOp_apply ⟨v, hv1⟩ j).trans (congrFun hmul j))
  intro k; induction k with
  | zero => simp
  | succ _ ih => exact LinearPMap.mem_domainPow_succ.mpr ⟨hv1, hTv.symm ▸ ih⟩

/-- Joint intended-domain non-vacuity witness on $\ell^2(\mathbb{N}, \mathbb{H})$ for `diagMultOp`
along $S_{\pi/2}$, exercising both odd ($n = 1$) and even ($n = 2$) domain powers at $\theta = 1/2$
and $p = 2$ on a nonzero non-commuting quaternionic sequence. -/
theorem nonvacuity_resolventCharacterization_diagMultOp :
    ∃ v : QuatSeqL2,
      IsMinimalGrowthOp diagMultOp (Real.pi / 2) 1 ∧
      (diagMultOp.domainPow 2 < diagMultOp.domainPow 1 ∧ diagMultOp.domainPow 1 < ⊤) ∧
      v ≠ 0 ∧ (∃ s q : ℍ, (v <• s) <• q ≠ (v <• q) <• s) ∧
      (∀ n ∈ ({1, 2} : Set ℕ),
        v ∈ Set.range ((domainPowOrigCouple diagMultOp n).sumSpaceEmbed ∘
          (domainPowOrigCouple diagMultOp n).toSum (1 / 2) 2) ∧
        MemLp (fun t : ℝ ↦
          t ^ ((n : ℝ) * (1 / 2)) * psiResolvent diagMultOp (Real.pi / 2) n v t)
          2 TauCeti.multHaar ∧
        0 < resolventStarNorm diagMultOp (Real.pi / 2) n (1 / 2) 2 v) := by
  let q₀ : ℍ := ⟨0, 1, 1, 0⟩
  let v : QuatSeqL2 := lp.single (E := fun _ : ℕ ↦ ℍ) 2 0 q₀
  have hq₀_ne : q₀ ≠ 0 := fun h ↦ by
    have hi := congrArg QuaternionAlgebra.imI h; norm_num [q₀] at hi
  have hv_norm : 0 < ‖v‖ := by
    rw [show v = lp.single (E := fun _ : ℕ ↦ ℍ) 2 0 q₀ from rfl,
      lp.norm_single (E := fun _ : ℕ ↦ ℍ) zero_lt_two 0 q₀]
    exact norm_pos_iff.mpr hq₀_ne
  have hnc : ∃ s q : ℍ, (v <• s) <• q ≠ (v <• q) <• s := ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, fun h ↦ by
    have h0 := congrArg (fun f : QuatSeqL2 ↦ (f 0).imI) h
    change (((v 0) * ⟨0, 1, 0, 0⟩) * ⟨0, 0, 1, 0⟩).imI =
      (((v 0) * ⟨0, 0, 1, 0⟩) * ⟨0, 1, 0, 0⟩).imI at h0
    rw [show v 0 = q₀ from lp.single_apply_self (E := fun _ : ℕ ↦ ℍ) 2 0 q₀] at h0
    norm_num [q₀] at h0⟩
  have hθ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨v, isMinimalGrowthOp_diagMultOp, diagMultOp_domainPow_strict_chain,
    norm_pos_iff.mp hv_norm, hnc, fun n hn_mem ↦ ?_⟩
  have hn1 : 1 ≤ n := by rcases hn_mem with rfl | rfl <;> omega
  let C := domainPowOrigCouple diagMultOp n
  let w : C.InterSpace := ⟨(v, DomainPowSpace.ofMem v (single_zero_mem_diagMultOp_domainPow q₀ n)),
    by rw [TauCeti.CompatibleCouple.mem_inter_iff]; rfl⟩
  have hrange : v ∈ Set.range (C.sumSpaceEmbed ∘ C.toSum (1 / 2) 2) :=
    ⟨C.ofInter (1 / 2) 2 hθ w, by
      rw [Function.comp_apply, C.toSum_ofInter hθ, C.interFst_apply,
        domainPowOrigCouple_sumSpaceEmbed_fstToSum]⟩
  exact ⟨hrange,
    (mem_range_domainPowOrigInterp_iff_memLp diagMultOp isMinimalGrowthOp_diagMultOp hn1 hθ 2).mp
      hrange,
    hv_norm.trans_le (norm_le_resolventStarNorm diagMultOp (Real.pi / 2) n (1 / 2) 2 v)⟩

end NonVacuity

end Papers.arxiv_2402_10383

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Sharma, Minh C. Tran, "Hamiltonian
   Simulation in the Interaction Picture Using the Magnus Expansion", arXiv:2404.02966,
   https://arxiv.org/abs/2404.02966. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02966.Pauli
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Lieb–Robinson Bound and Light-Cone Truncation

This module proves the Lieb–Robinson commutator bound for geometrically local 1D qubit
Hamiltonians (Appendix A, main.tex:L600), a concrete counterexample demonstrating that main.tex:L600
requires disjoint supports `Disjoint X Y`, and the Section 3 light-cone truncation bound for
Heisenberg evolution (main.tex:L275).

## Main definitions

* `Papers.arxiv_2404_02966.liebRobinsonVel`: Lieb–Robinson velocity `2 e (4 χ + 1)`.
* `lightConeHam`: restriction of a geometrically local Hamiltonian to terms within distance `R`
  of a region `X`.

## Main results

* `lieb_robinson_bound`, `lieb_robinson_bound_zero`: Lieb–Robinson bound (Appendix A, main.tex:L600)
  for geometrically local Hamiltonians of interaction range `χ ≥ 1` and `χ = 0`.
* `lieb_robinson_non_disjoint_counterexample`: refutation of main.tex:L600 when `X` and `Y` overlap.
* `sum_exp_tail_le`, `norm_heisenbergEvol_sub_lightConeHam`: exponential tail bound and
  Section 3 light-cone truncation error bound (main.tex:L275).
-/

public section

noncomputable section

open Complex Matrix Filter Topology intervalIntegral
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02966

section LiebRobinson

/-- The Lieb–Robinson velocity `v = 2 e (4 χ + 1)` for a 1D geometrically local Hamiltonian of
interaction range `χ`. -/
def liebRobinsonVel (χ : ℕ) : ℝ :=
  2 * Real.exp 1 * (4 * (χ : ℝ) + 1)

/-- `liebRobinsonVel χ` is strictly positive for all `χ`. -/
lemma liebRobinsonVel_pos (χ : ℕ) : 0 < liebRobinsonVel χ := by
  unfold liebRobinsonVel
  positivity

/-- Left-ordered Dyson series of a continuous skew-adjoint generator is unitary. -/
lemma dysonSeriesLeft_mem_unitary {n : ℕ} {p : ℝ → QubitOp n}
    (hp : Continuous p) (hskew : ∀ s, star (p s) = -p s) (t : ℝ) :
    TauCeti.dysonSeriesLeft p t ∈ unitary (QubitOp n) := by
  have hOp : MulOpposite.op (TauCeti.dysonSeriesLeft p t) ∈ unitary (QubitOp n)ᵐᵒᵖ := by
    rw [TauCeti.op_dysonSeriesLeft]
    refine TauCeti.dysonSeries_mem_unitary (MulOpposite.continuous_op.comp hp) ?_ t
    intro s
    dsimp only [Function.comp_apply]
    rw [← MulOpposite.op_star, hskew s, MulOpposite.op_neg]
  rw [Unitary.mem_iff] at hOp ⊢
  constructor
  · apply MulOpposite.op_injective
    simpa [MulOpposite.op_mul, MulOpposite.op_star] using hOp.2
  · apply MulOpposite.op_injective
    simpa [MulOpposite.op_mul, MulOpposite.op_star] using hOp.1

/-- Commutator norm bound `‖[A, B]‖ ≤ 2 ‖A‖ ‖B‖`. -/
lemma norm_lie_le {n : ℕ} (A B : QubitOp n) : ‖⁅A, B⁆‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  rw [Ring.lie_def]
  calc ‖A * B - B * A‖ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖A‖ * ‖B‖ := by ring

/-- Continuity of `s ↦ ⁅f s, g s⁆` for continuous matrix-valued curves. -/
private lemma continuous_lie_fun {n : ℕ} {f g : ℝ → QubitOp n}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun s => ⁅f s, g s⁆) := by
  have h : (fun s => ⁅f s, g s⁆) = fun s => f s * g s - g s * f s :=
    funext fun s => Ring.lie_def _ _
  rw [h]
  exact (hf.mul hg).sub (hg.mul hf)

/-- Jacobi identity in `QubitOp n`: `[[a, b], c] = [a, [b, c]] - [b, [a, c]]`. -/
private lemma lie_jacobi_op {n : ℕ} (a b c : QubitOp n) :
    ⁅⁅a, b⁆, c⁆ = ⁅a, ⁅b, c⁆⁆ - ⁅b, ⁅a, c⁆⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

/-- Fundamental Lieb–Robinson integral inequality: for a geometrically local Hamiltonian
`H = ∑_{m ∈ Λ} h m` with term supports `S m`, any `O_Z` supported on `Z` and any `O_X`,
`‖[τ_t(O_Z), O_X]‖ ≤ ‖[O_Z, O_X]‖ + 2 ‖O_Z‖ ∑_{m : S m ∩ Z ≠ ∅} ∫₀ᵗ ‖[τ_s(h m), O_X]‖ ds`. -/
private lemma lieb_robinson_integral_step {n : ℕ} {S : ℕ → Finset ℕ} {h : ℕ → QubitOp n}
    (hHerm : ∀ m ∈ Lattice n, (h m).IsHermitian)
    (hSupp : ∀ m ∈ Lattice n, SupportedOn n (S m) (h m))
    {Z : Finset ℕ} {O_Z O_X : QubitOp n} (hZ : SupportedOn n Z O_Z)
    {t : ℝ} (ht : 0 ≤ t) :
    let H := ∑ m ∈ Lattice n, h m
    let N := (Lattice n).filter (fun m => ¬ Disjoint (S m) Z)
    ‖⁅heisenbergEvol H t O_Z, O_X⁆‖ ≤
      ‖⁅O_Z, O_X⁆‖ +
        2 * ‖O_Z‖ * ∑ m ∈ N, ∫ s in (0 : ℝ)..t, ‖⁅heisenbergEvol H s (h m), O_X⁆‖ := by
  intro H N
  have hHHerm : H.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun m hm => hHerm m hm
  have hHcomm : ∀ s, heisenbergEvol H s H = H := by
    intro s
    rw [heisenbergEvol_eq_timeEvol, (commute_timeEvol_self H (-s)).eq, mul_assoc,
      timeEvol_neg_mul, mul_one]
  have hlie_H : ⁅H, O_Z⁆ = ∑ m ∈ N, ⁅h m, O_Z⁆ := by
    rw [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [← Ring.lie_def]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    by_cases hnd : Disjoint (S m) Z
    · simp [hnd, lie_eq_zero_of_supportedOn_disjoint hnd (hSupp m hm) hZ]
    · simp [hnd]
  let F : ℝ → QubitOp n := fun s => ⁅heisenbergEvol H s O_Z, O_X⁆
  let K : ℝ → QubitOp n := fun s => ∑ m ∈ N, heisenbergEvol H s (h m)
  let R : ℝ → QubitOp n := fun s =>
    ∑ m ∈ N, ⁅heisenbergEvol H s O_Z, ⁅heisenbergEvol H s (h m), O_X⁆⁆
  have hK_cont : Continuous K :=
    continuous_finset_sum_fun N fun m _ => continuous_heisenbergEvol H (h m)
  have hK_herm : ∀ s, (K s).IsHermitian := fun s => by
    rw [Matrix.IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    exact heisenbergEvol_isHermitian hHHerm (hHerm m (Finset.mem_filter.mp hm).1) s
  have hK_skew : ∀ s, star (Complex.I • K s) = -(Complex.I • K s) := fun s => by
    have h1 := skew_I_mul_smul_of_isHermitian (hK_herm s) 1
    simpa using h1
  let W : ℝ → QubitOp n := fun s => TauCeti.dysonSeriesLeft (fun u => Complex.I • K u) s
  have hW_unit : ∀ s, W s ∈ unitary (QubitOp n) :=
    dysonSeriesLeft_mem_unitary (hK_cont.const_smul Complex.I) hK_skew
  have hW_deriv : ∀ s, HasDerivAt W ((Complex.I • K s) * W s) s :=
    TauCeti.hasDerivAt_dysonSeriesLeft (hK_cont.const_smul Complex.I)
  have hWstar_deriv :
      ∀ s, HasDerivAt (fun u => star (W u)) (star (W s) * (-(Complex.I • K s))) s := by
    intro s
    have hs := (hW_deriv s).star
    rw [star_mul, hK_skew s] at hs
    exact hs
  have hF_deriv : ∀ s, HasDerivAt F (Complex.I • ⁅K s, F s⁆ - Complex.I • R s) s := by
    intro s
    have hO := hasDerivAt_heisenbergEvol H O_Z s
    have hF0 : HasDerivAt F ⁅Complex.I • ⁅H, heisenbergEvol H s O_Z⁆, O_X⁆ s := by
      have h1 : HasDerivAt (fun u => heisenbergEvol H u O_Z * O_X - O_X * heisenbergEvol H u O_Z)
          ((Complex.I • ⁅H, heisenbergEvol H s O_Z⁆) * O_X -
            O_X * (Complex.I • ⁅H, heisenbergEvol H s O_Z⁆)) s :=
        (hO.mul_const O_X).sub (hO.const_mul O_X)
      simpa only [F, Ring.lie_def] using h1
    convert hF0 using 1
    have hH_ev : ⁅H, heisenbergEvol H s O_Z⁆ =
        ∑ m ∈ N, ⁅heisenbergEvol H s (h m), heisenbergEvol H s O_Z⁆ := by
      calc ⁅H, heisenbergEvol H s O_Z⁆
          = ⁅heisenbergEvol H s H, heisenbergEvol H s O_Z⁆ := by rw [hHcomm s]
        _ = heisenbergEvol H s ⁅H, O_Z⁆ := (heisenbergEvol_lie H s H O_Z).symm
        _ = heisenbergEvol H s (∑ m ∈ N, ⁅h m, O_Z⁆) := by rw [hlie_H]
        _ = ∑ m ∈ N, heisenbergEvol H s ⁅h m, O_Z⁆ := heisenbergEvol_sum N H s _
        _ = ∑ m ∈ N, ⁅heisenbergEvol H s (h m), heisenbergEvol H s O_Z⁆ :=
            Finset.sum_congr rfl fun m _ => heisenbergEvol_lie H s (h m) O_Z
    rw [hH_ev, smul_lie_complex]
    have hsum_lie : ⁅∑ m ∈ N, ⁅heisenbergEvol H s (h m), heisenbergEvol H s O_Z⁆, O_X⁆ =
        ∑ m ∈ N, ⁅⁅heisenbergEvol H s (h m), heisenbergEvol H s O_Z⁆, O_X⁆ := by
      rw [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => (Ring.lie_def _ _).symm
    have hK_lie : ⁅K s, F s⁆ = ∑ m ∈ N, ⁅heisenbergEvol H s (h m), F s⁆ := by
      rw [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => (Ring.lie_def _ _).symm
    rw [hsum_lie, hK_lie, ← smul_sub]
    congr 1
    rw [show R s = ∑ m ∈ N, ⁅heisenbergEvol H s O_Z, ⁅heisenbergEvol H s (h m), O_X⁆⁆ from rfl,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => (lie_jacobi_op _ _ _).symm
  let G : ℝ → QubitOp n := fun s => star (W s) * F s * W s
  have hG_deriv : ∀ s, HasDerivAt G (star (W s) * (-(Complex.I • R s)) * W s) s := by
    intro s
    have h1 := ((hWstar_deriv s).mul (hF_deriv s)).mul (hW_deriv s)
    convert h1 using 1
    simp only [Pi.mul_apply, Ring.lie_def, smul_sub, sub_mul, mul_sub, add_mul, neg_mul, mul_neg,
      smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    abel
  have hR_cont : Continuous R :=
    continuous_finset_sum_fun N fun m _ =>
      continuous_lie_fun (continuous_heisenbergEvol H O_Z)
        (continuous_lie_fun (continuous_heisenbergEvol H (h m)) continuous_const)
  have hW_cont : Continuous W :=
    continuous_iff_continuousAt.mpr fun s => (hW_deriv s).continuousAt
  have hG'_cont : Continuous (fun s => star (W s) * (-(Complex.I • R s)) * W s) :=
    (hW_cont.star.mul (hR_cont.const_smul Complex.I).neg).mul hW_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hG_deriv s) (hG'_cont.intervalIntegrable 0 t)
  have hGt : G t = G 0 + ∫ s in (0 : ℝ)..t, star (W s) * (-(Complex.I • R s)) * W s :=
    eq_add_of_sub_eq' hftc.symm
  have hnormGt : ‖G t‖ = ‖F t‖ := by
    have h := norm_conj_of_mem_unitary (Unitary.star_mem (hW_unit t)) (F t)
    simpa [G, star_star] using h
  have hnormG0 : ‖G 0‖ = ‖F 0‖ := by
    have h := norm_conj_of_mem_unitary (Unitary.star_mem (hW_unit 0)) (F 0)
    simpa [G, star_star] using h
  have hF0 : F 0 = ⁅O_Z, O_X⁆ := by simp [F]
  have hint_norm : ‖∫ s in (0 : ℝ)..t, star (W s) * (-(Complex.I • R s)) * W s‖ ≤
      2 * ‖O_Z‖ * ∑ m ∈ N, ∫ s in (0 : ℝ)..t, ‖⁅heisenbergEvol H s (h m), O_X⁆‖ := by
    calc ‖∫ s in (0 : ℝ)..t, star (W s) * (-(Complex.I • R s)) * W s‖
        ≤ ∫ s in (0 : ℝ)..t, ‖star (W s) * (-(Complex.I • R s)) * W s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ = ∫ s in (0 : ℝ)..t, ‖R s‖ := by
          refine intervalIntegral.integral_congr fun s _ => ?_
          have h := norm_conj_of_mem_unitary (Unitary.star_mem (hW_unit s)) (-(Complex.I • R s))
          simp only [star_star] at h
          rw [h, norm_neg, norm_smul, Complex.norm_I, one_mul]
      _ ≤ ∫ s in (0 : ℝ)..t,
            (2 * ‖O_Z‖ * ∑ m ∈ N, ‖⁅heisenbergEvol H s (h m), O_X⁆‖) := by
          refine intervalIntegral.integral_mono_on ht (hR_cont.norm.intervalIntegrable 0 t) ?_ ?_
          · exact (continuous_const.mul (continuous_finset_sum_fun N fun m _ =>
              (continuous_lie_fun (continuous_heisenbergEvol H (h m))
                continuous_const).norm)).intervalIntegrable 0 t
          · intro s _
            calc ‖R s‖ ≤ ∑ m ∈ N, ‖⁅heisenbergEvol H s O_Z, ⁅heisenbergEvol H s (h m), O_X⁆⁆‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ m ∈ N, 2 * ‖O_Z‖ * ‖⁅heisenbergEvol H s (h m), O_X⁆‖ := by
                  refine Finset.sum_le_sum fun m _ => ?_
                  have hle := norm_lie_le (heisenbergEvol H s O_Z) ⁅heisenbergEvol H s (h m), O_X⁆
                  rwa [norm_heisenbergEvol hHHerm] at hle
              _ = 2 * ‖O_Z‖ * ∑ m ∈ N, ‖⁅heisenbergEvol H s (h m), O_X⁆‖ := by
                  rw [Finset.mul_sum]
      _ = 2 * ‖O_Z‖ * ∑ m ∈ N, ∫ s in (0 : ℝ)..t, ‖⁅heisenbergEvol H s (h m), O_X⁆‖ := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral_finset_sum_fun]
          intro m _
          exact (continuous_lie_fun (continuous_heisenbergEvol H (h m))
            continuous_const).norm.intervalIntegrable 0 t
  calc ‖F t‖ = ‖G t‖ := hnormGt.symm
    _ ≤ ‖G 0‖ + ‖∫ s in (0 : ℝ)..t, star (W s) * (-(Complex.I • R s)) * W s‖ := by
        rw [hGt]; exact norm_add_le _ _
    _ ≤ ‖⁅O_Z, O_X⁆‖ +
        2 * ‖O_Z‖ * ∑ m ∈ N, ∫ s in (0 : ℝ)..t, ‖⁅heisenbergEvol H s (h m), O_X⁆‖ := by
        rw [hnormG0, hF0]; linarith

/-- Helper: cardinality of the interaction neighborhood `N(Y)` of a subset `Y`. -/
private lemma card_nbr_le {n χ : ℕ} {S : ℕ → Finset ℕ}
    (hMem : ∀ m ∈ Lattice n, m ∈ S m)
    (hDiam : ∀ m ∈ Lattice n, ∀ x ∈ S m, ∀ y ∈ S m, Nat.dist x y ≤ χ)
    (Y : Finset ℕ) :
    ((Lattice n).filter (fun m => ¬ Disjoint (S m) Y)).card ≤ Y.card * (2 * χ + 1) := by
  have hsub : (Lattice n).filter (fun m => ¬ Disjoint (S m) Y) ⊆
      Y.biUnion (fun y => ball n y χ) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    rcases Finset.not_disjoint_iff.mp hm.2 with ⟨y, hyS, hyY⟩
    rw [Finset.mem_biUnion]
    refine ⟨y, hyY, ?_⟩
    rw [mem_ball]
    exact ⟨Finset.mem_range.mp hm.1, hDiam m hm.1 y hyS m (hMem m hm.1)⟩
  calc ((Lattice n).filter (fun m => ¬ Disjoint (S m) Y)).card
      ≤ (Y.biUnion (fun y => ball n y χ)).card := Finset.card_le_card hsub
    _ ≤ ∑ y ∈ Y, (ball n y χ).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ Y, (2 * χ + 1) := Finset.sum_le_sum fun y _ => card_ball_le n y χ
    _ = Y.card * (2 * χ + 1) := by simp

/-- Helper: cardinality of the interaction neighborhood `N(S m)` of a single local term. -/
private lemma card_nbr_term_le {n χ : ℕ} {S : ℕ → Finset ℕ}
    (hMem : ∀ m ∈ Lattice n, m ∈ S m)
    (hDiam : ∀ m ∈ Lattice n, ∀ x ∈ S m, ∀ y ∈ S m, Nat.dist x y ≤ χ)
    {m : ℕ} (hm : m ∈ Lattice n) :
    ((Lattice n).filter (fun m' => ¬ Disjoint (S m') (S m))).card ≤ 4 * χ + 1 := by
  have hsub : (Lattice n).filter (fun m' => ¬ Disjoint (S m') (S m)) ⊆ ball n m (2 * χ) := by
    intro m' hm'
    rw [Finset.mem_filter] at hm'
    rcases Finset.not_disjoint_iff.mp hm'.2 with ⟨x, hx', hx⟩
    rw [mem_ball]
    refine ⟨Finset.mem_range.mp hm'.1, ?_⟩
    have h1 : Nat.dist m x ≤ χ := hDiam m hm m (hMem m hm) x hx
    have h2 : Nat.dist x m' ≤ χ := hDiam m' hm'.1 x hx' m' (hMem m' hm'.1)
    have htri : Nat.dist m m' ≤ Nat.dist m x + Nat.dist x m' :=
      Nat.dist.triangle_inequality m x m'
    omega
  calc ((Lattice n).filter (fun m' => ¬ Disjoint (S m') (S m))).card
      ≤ (ball n m (2 * χ)).card := Finset.card_le_card hsub
    _ ≤ 2 * (2 * χ) + 1 := card_ball_le n m (2 * χ)
    _ = 4 * χ + 1 := by omega

/-- Helper: integrating a polynomial series term by term on `[0, t]`. -/
private lemma integral_taylor_sum (K : ℕ) (c : ℕ → ℝ) (rem t : ℝ) :
    ∫ s in (0 : ℝ)..t,
        ((∑ k ∈ Finset.range K, s ^ k / (k.factorial : ℝ) * c k) +
          s ^ K / (K.factorial : ℝ) * rem) =
      (∑ k ∈ Finset.range K, t ^ (k + 1) / ((k + 1).factorial : ℝ) * c k) +
        t ^ (K + 1) / ((K + 1).factorial : ℝ) * rem := by
  have hi1 : IntervalIntegrable (fun s : ℝ =>
      ∑ k ∈ Finset.range K, s ^ k / (k.factorial : ℝ) * c k) MeasureTheory.volume 0 t :=
    (continuous_finset_sum_fun (Finset.range K) fun k _ =>
      ((continuous_pow k).div_const _).mul continuous_const).intervalIntegrable 0 t
  have hi2 : IntervalIntegrable (fun s : ℝ => s ^ K / (K.factorial : ℝ) * rem)
      MeasureTheory.volume 0 t :=
    (((continuous_pow K).div_const _).mul continuous_const).intervalIntegrable 0 t
  have hpow_int : ∀ j : ℕ, ∀ r : ℝ,
      ∫ s in (0 : ℝ)..t, s ^ j / (j.factorial : ℝ) * r =
        t ^ (j + 1) / ((j + 1).factorial : ℝ) * r := by
    intro j r
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
      integral_pow, zero_pow (Nat.succ_ne_zero j), sub_zero, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral_finset_sum_fun]
  · simp_rw [hpow_int]
  · intro k _
    exact (((continuous_pow k).div_const _).mul continuous_const).intervalIntegrable 0 t

/-- Helper: iterating the Lieb–Robinson integral inequality `K` times on the term commutators
`u m t = ‖[τ_t(h m), O_X]‖`. -/
private lemma lieb_robinson_iter {n χ : ℕ} {S : ℕ → Finset ℕ} {h : ℕ → QubitOp n}
    (hHerm : ∀ m ∈ Lattice n, (h m).IsHermitian)
    (hNorm : ∀ m ∈ Lattice n, ‖h m‖ ≤ 1)
    (hMem : ∀ m ∈ Lattice n, m ∈ S m)
    (hDiam : ∀ m ∈ Lattice n, ∀ x ∈ S m, ∀ y ∈ S m, Nat.dist x y ≤ χ)
    (hSupp : ∀ m ∈ Lattice n, SupportedOn n (S m) (h m))
    {X : Finset ℕ} {O_X : QubitOp n} (hX : SupportedOn n X O_X) :
    let H := ∑ m ∈ Lattice n, h m
    let T : (ℕ → ℝ) → (ℕ → ℝ) := fun f m =>
      2 * ∑ m' ∈ (Lattice n).filter (fun m' => ¬ Disjoint (S m') (S m)), f m'
    let a₀ : ℕ → ℝ := fun m => if Disjoint (S m) X then 0 else 2 * ‖O_X‖
    let D : ℝ := 2 * (4 * (χ : ℝ) + 1)
    ∀ (K : ℕ) (m : ℕ), m ∈ Lattice n → ∀ t : ℝ, 0 ≤ t →
      ‖⁅heisenbergEvol H t (h m), O_X⁆‖ ≤
        (∑ k ∈ Finset.range K, t ^ k / (k.factorial : ℝ) * (T^[k] a₀ m)) +
          t ^ K / (K.factorial : ℝ) * (D ^ K * (2 * ‖O_X‖)) := by
  intro H T a₀ D K
  have hHHerm : H.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun m hm => hHerm m hm
  induction K with
  | zero =>
    intro m hm t _
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul]
    calc ‖⁅heisenbergEvol H t (h m), O_X⁆‖
        ≤ 2 * ‖heisenbergEvol H t (h m)‖ * ‖O_X‖ := norm_lie_le _ _
      _ = 2 * ‖h m‖ * ‖O_X‖ := by rw [norm_heisenbergEvol hHHerm]
      _ ≤ 2 * 1 * ‖O_X‖ := by nlinarith [hNorm m hm, norm_nonneg O_X]
      _ = 2 * ‖O_X‖ := by ring
  | succ K ih =>
    intro m hm t ht
    have hstep := lieb_robinson_integral_step hHerm hSupp (hSupp m hm) (O_X := O_X) ht
    have hinit : ‖⁅h m, O_X⁆‖ ≤ a₀ m := by
      dsimp [a₀]
      split_ifs with hdisj
      · rw [lie_eq_zero_of_supportedOn_disjoint hdisj (hSupp m hm) hX, norm_zero]
      · calc ‖⁅h m, O_X⁆‖ ≤ 2 * ‖h m‖ * ‖O_X‖ := norm_lie_le _ _
          _ ≤ 2 * 1 * ‖O_X‖ := by nlinarith [hNorm m hm, norm_nonneg O_X]
          _ = 2 * ‖O_X‖ := by ring
    have hhm_le : 2 * ‖h m‖ ≤ 2 := by linarith [hNorm m hm]
    have hsum_nonneg : 0 ≤ ∑ m' ∈ (Lattice n).filter (fun m' => ¬ Disjoint (S m') (S m)),
        ∫ s in (0 : ℝ)..t, ‖⁅heisenbergEvol H s (h m'), O_X⁆‖ :=
      Finset.sum_nonneg fun m' _ => intervalIntegral.integral_nonneg ht fun s _ => norm_nonneg _
    have hstep2 : ‖⁅heisenbergEvol H t (h m), O_X⁆‖ ≤
        a₀ m + 2 * ∑ m' ∈ (Lattice n).filter (fun m' => ¬ Disjoint (S m') (S m)),
          ∫ s in (0 : ℝ)..t, ‖⁅heisenbergEvol H s (h m'), O_X⁆‖ := by
      have hmul := mul_le_mul_of_nonneg_right hhm_le hsum_nonneg
      linarith
    have hint_bound : ∀ m' ∈ (Lattice n).filter (fun m' => ¬ Disjoint (S m') (S m)),
        ∫ s in (0 : ℝ)..t, ‖⁅heisenbergEvol H s (h m'), O_X⁆‖ ≤
          (∑ k ∈ Finset.range K,
            t ^ (k + 1) / ((k + 1).factorial : ℝ) * (T^[k] a₀ m')) +
          t ^ (K + 1) / ((K + 1).factorial : ℝ) * (D ^ K * (2 * ‖O_X‖)) := by
      intro m' hm'
      have hm'Lat : m' ∈ Lattice n := (Finset.mem_filter.mp hm').1
      have hcont_l : Continuous (fun s => ‖⁅heisenbergEvol H s (h m'), O_X⁆‖) :=
        (continuous_lie_fun (continuous_heisenbergEvol H (h m')) continuous_const).norm
      have hcont_r : Continuous (fun s : ℝ =>
          (∑ k ∈ Finset.range K, s ^ k / (k.factorial : ℝ) * (T^[k] a₀ m')) +
            s ^ K / (K.factorial : ℝ) * (D ^ K * (2 * ‖O_X‖))) :=
        (continuous_finset_sum_fun (Finset.range K) fun k _ =>
          ((continuous_pow k).div_const _).mul continuous_const).add
          (((continuous_pow K).div_const _).mul continuous_const)
      calc ∫ s in (0 : ℝ)..t, ‖⁅heisenbergEvol H s (h m'), O_X⁆‖
          ≤ ∫ s in (0 : ℝ)..t,
              ((∑ k ∈ Finset.range K, s ^ k / (k.factorial : ℝ) * (T^[k] a₀ m')) +
                s ^ K / (K.factorial : ℝ) * (D ^ K * (2 * ‖O_X‖))) :=
            intervalIntegral.integral_mono_on ht (hcont_l.intervalIntegrable 0 t)
              (hcont_r.intervalIntegrable 0 t) fun s hs => ih m' hm'Lat s hs.1
        _ = _ := integral_taylor_sum K (fun k => T^[k] a₀ m') (D ^ K * (2 * ‖O_X‖)) t
    have hsum_le := Finset.sum_le_sum hint_bound
    rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum_le
    have hsum_main :
        2 * ∑ k ∈ Finset.range K,
          ∑ m' ∈ (Lattice n).filter (fun m' => ¬ Disjoint (S m') (S m)),
            t ^ (k + 1) / ((k + 1).factorial : ℝ) * (T^[k] a₀ m') =
        ∑ k ∈ Finset.range K,
          t ^ (k + 1) / ((k + 1).factorial : ℝ) * (T^[k + 1] a₀ m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, Function.iterate_succ_apply']
      dsimp [T]
      ring
    have hsum_rem :
        2 * ∑ _m' ∈ (Lattice n).filter (fun m' => ¬ Disjoint (S m') (S m)),
          t ^ (K + 1) / ((K + 1).factorial : ℝ) * (D ^ K * (2 * ‖O_X‖)) ≤
        t ^ (K + 1) / ((K + 1).factorial : ℝ) * (D ^ (K + 1) * (2 * ‖O_X‖)) := by
      have hcard : (((Lattice n).filter (fun m' => ¬ Disjoint (S m') (S m))).card : ℝ) ≤
          4 * (χ : ℝ) + 1 := by
        exact_mod_cast card_nbr_term_le hMem hDiam hm
      have hnonneg : 0 ≤ t ^ (K + 1) / ((K + 1).factorial : ℝ) * (D ^ K * (2 * ‖O_X‖)) := by
        positivity
      rw [Finset.sum_const, nsmul_eq_mul]
      calc 2 * ((((Lattice n).filter (fun m' => ¬ Disjoint (S m') (S m))).card : ℝ) *
              (t ^ (K + 1) / ((K + 1).factorial : ℝ) * (D ^ K * (2 * ‖O_X‖))))
          ≤ 2 * ((4 * (χ : ℝ) + 1) *
              (t ^ (K + 1) / ((K + 1).factorial : ℝ) * (D ^ K * (2 * ‖O_X‖)))) := by
            have := mul_le_mul_of_nonneg_right hcard hnonneg
            linarith
        _ = t ^ (K + 1) / ((K + 1).factorial : ℝ) * (D ^ (K + 1) * (2 * ‖O_X‖)) := by
            rw [pow_succ]; dsimp [D]; ring
    have hrange : (∑ k ∈ Finset.range (K + 1), t ^ k / (k.factorial : ℝ) * (T^[k] a₀ m)) =
        a₀ m + ∑ k ∈ Finset.range K,
          t ^ (k + 1) / ((k + 1).factorial : ℝ) * (T^[k + 1] a₀ m) := by
      rw [Finset.sum_range_succ', add_comm]
      simp
    rw [hrange]
    linarith [mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 2)]

/-- Finite-range propagation: `(T^[k] a₀) m = 0` whenever `S m` is at distance `≥ k * χ + 1`
from `X`. -/
private lemma iter_eq_zero_of_dist {n χ : ℕ} {S : ℕ → Finset ℕ}
    (hDiam : ∀ m ∈ Lattice n, ∀ x ∈ S m, ∀ y ∈ S m, Nat.dist x y ≤ χ)
    {X : Finset ℕ} {C : ℝ} :
    let T : (ℕ → ℝ) → (ℕ → ℝ) := fun f m =>
      2 * ∑ m' ∈ (Lattice n).filter (fun m' => ¬ Disjoint (S m') (S m)), f m'
    let a₀ : ℕ → ℝ := fun m => if Disjoint (S m) X then 0 else C
    ∀ (k m : ℕ), m ∈ Lattice n →
      (∀ x ∈ X, ∀ z ∈ S m, k * χ + 1 ≤ Nat.dist x z) → T^[k] a₀ m = 0 := by
  intro T a₀ k
  induction k with
  | zero =>
    intro m _ hdist
    simp only [Function.iterate_zero, id_eq, a₀]
    have hdisj : Disjoint (S m) X := by
      rw [Finset.disjoint_left]
      intro z hzS hzX
      have h1 := hdist z hzX z hzS
      simp at h1
    simp [hdisj]
  | succ k ih =>
    intro m _ hdist
    rw [Function.iterate_succ_apply']
    dsimp [T]
    suffices h : ∑ m' ∈ (Lattice n).filter (fun m' => ¬ Disjoint (S m') (S m)), T^[k] a₀ m' = 0 by
      rw [h, mul_zero]
    refine Finset.sum_eq_zero fun m' hm' => ?_
    rw [Finset.mem_filter] at hm'
    rcases Finset.not_disjoint_iff.mp hm'.2 with ⟨w, hw', hw⟩
    refine ih m' hm'.1 fun x hx z' hz' => ?_
    have h1 := hdist x hx w hw
    have h2 : Nat.dist z' w ≤ χ := hDiam m' hm'.1 z' hz' w hw'
    have htri : Nat.dist x w ≤ Nat.dist x z' + Nat.dist z' w :=
      Nat.dist.triangle_inequality x z' w
    have hmul : (k + 1) * χ = k * χ + χ := by ring
    omega

/-- Pointwise upper bound `(T^[k] a₀) m ≤ D^k * C`. -/
private lemma iter_le_pow {n χ : ℕ} {S : ℕ → Finset ℕ}
    (hMem : ∀ m ∈ Lattice n, m ∈ S m)
    (hDiam : ∀ m ∈ Lattice n, ∀ x ∈ S m, ∀ y ∈ S m, Nat.dist x y ≤ χ)
    {X : Finset ℕ} {C : ℝ} (hC : 0 ≤ C) :
    let T : (ℕ → ℝ) → (ℕ → ℝ) := fun f m =>
      2 * ∑ m' ∈ (Lattice n).filter (fun m' => ¬ Disjoint (S m') (S m)), f m'
    let a₀ : ℕ → ℝ := fun m => if Disjoint (S m) X then 0 else C
    let D : ℝ := 2 * (4 * (χ : ℝ) + 1)
    ∀ (k m : ℕ), m ∈ Lattice n → 0 ≤ T^[k] a₀ m ∧ T^[k] a₀ m ≤ D ^ k * C := by
  intro T a₀ D k
  induction k with
  | zero =>
    intro m _
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, a₀]
    split_ifs
    · exact ⟨le_rfl, hC⟩
    · exact ⟨hC, le_rfl⟩
  | succ k ih =>
    intro m hm
    rw [Function.iterate_succ_apply']
    dsimp [T]
    constructor
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun m' hm' =>
        (ih m' (Finset.mem_filter.mp hm').1).1)
    · have hcard : (((Lattice n).filter (fun m' => ¬ Disjoint (S m') (S m))).card : ℝ) ≤
          4 * (χ : ℝ) + 1 := by
        exact_mod_cast card_nbr_term_le hMem hDiam hm
      have hDnonneg : 0 ≤ D ^ k * C := by positivity
      calc 2 * ∑ m' ∈ (Lattice n).filter (fun m' => ¬ Disjoint (S m') (S m)), T^[k] a₀ m'
          ≤ 2 * ∑ _m' ∈ (Lattice n).filter (fun m' => ¬ Disjoint (S m') (S m)), (D ^ k * C) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m' hm' =>
              (ih m' (Finset.mem_filter.mp hm').1).2) (by norm_num)
        _ = 2 * ((((Lattice n).filter (fun m' => ¬ Disjoint (S m') (S m))).card : ℝ) *
              (D ^ k * C)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * ((4 * (χ : ℝ) + 1) * (D ^ k * C)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hDnonneg) (by norm_num)
        _ = D ^ (k + 1) * C := by rw [pow_succ]; dsimp [D]; ring

/-- One-sided Lieb–Robinson bound (for `0 ≤ t`, scaling with `Y.card`) for `χ ≥ 1`. -/
private lemma lieb_robinson_bound_nonneg_right {n χ : ℕ} (hχ : 1 ≤ χ)
    {H O_X O_Y : QubitOp n} {X Y : Finset ℕ} {R : ℕ}
    (hH : IsGeometricallyLocal n χ H)
    (hX : SupportedOn n X O_X) (hY : SupportedOn n Y O_Y)
    (hdisj : Disjoint X Y) (hR : ∀ x ∈ X, ∀ y ∈ Y, R ≤ Nat.dist x y)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖⁅heisenbergEvol H t O_Y, O_X⁆‖ ≤
      2 * (Y.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
        (Real.exp (liebRobinsonVel χ * t) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by
  rcases isGeometricallyLocal_iff.mp hH with ⟨S, h, rfl, hprop⟩
  have hHerm : ∀ m ∈ Lattice n, (h m).IsHermitian := fun m hm => (hprop m hm).1
  have hNorm : ∀ m ∈ Lattice n, ‖h m‖ ≤ 1 := fun m hm => (hprop m hm).2.1
  have hMem : ∀ m ∈ Lattice n, m ∈ S m := fun m hm => (hprop m hm).2.2.2.1
  have hDiam : ∀ m ∈ Lattice n, ∀ x ∈ S m, ∀ y ∈ S m, Nat.dist x y ≤ χ :=
    fun m hm => (hprop m hm).2.2.2.2.1
  have hSupp : ∀ m ∈ Lattice n, SupportedOn n (S m) (h m) :=
    fun m hm => (hprop m hm).2.2.2.2.2
  let H := ∑ m ∈ Lattice n, h m
  let N := (Lattice n).filter (fun m => ¬ Disjoint (S m) Y)
  let T : (ℕ → ℝ) → (ℕ → ℝ) := fun f m =>
    2 * ∑ m' ∈ (Lattice n).filter (fun m' => ¬ Disjoint (S m') (S m)), f m'
  let a₀ : ℕ → ℝ := fun m => if Disjoint (S m) X then 0 else 2 * ‖O_X‖
  let D : ℝ := 2 * (4 * (χ : ℝ) + 1)
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hχpos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hχ)
  have hstep0 := lieb_robinson_integral_step hHerm hSupp hY (O_X := O_X) ht
  dsimp only at hstep0
  rw [lie_eq_zero_of_supportedOn_disjoint hdisj.symm hY hX, norm_zero, zero_add] at hstep0
  have hiter := lieb_robinson_iter hHerm hNorm hMem hDiam hSupp hX
  have hle_K : ∀ K : ℕ, ‖⁅heisenbergEvol H t O_Y, O_X⁆‖ ≤
      2 * (Y.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
        (Real.exp (liebRobinsonVel χ * t) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) +
      (2 * ‖O_Y‖ * (N.card : ℝ) * (2 * ‖O_X‖) * t) * ((D * t) ^ K / (K.factorial : ℝ)) := by
    intro K
    have hint_m : ∀ m ∈ N,
        ∫ s in (0 : ℝ)..t, ‖⁅heisenbergEvol H s (h m), O_X⁆‖ ≤
          (∑ k ∈ Finset.range K,
            t ^ (k + 1) / ((k + 1).factorial : ℝ) *
              (D ^ k * (2 * ‖O_X‖) * (Real.exp 1) ^ (k + 1) * Real.exp (-(R : ℝ) / (χ : ℝ)))) +
          t ^ (K + 1) / ((K + 1).factorial : ℝ) * (D ^ K * (2 * ‖O_X‖)) := by
      intro m hm
      have hmLat : m ∈ Lattice n := (Finset.mem_filter.mp hm).1
      have hcont_l : Continuous (fun s => ‖⁅heisenbergEvol H s (h m), O_X⁆‖) :=
        (continuous_lie_fun (continuous_heisenbergEvol H (h m)) continuous_const).norm
      have hcont_r : Continuous (fun s : ℝ =>
          (∑ k ∈ Finset.range K, s ^ k / (k.factorial : ℝ) * (T^[k] a₀ m)) +
            s ^ K / (K.factorial : ℝ) * (D ^ K * (2 * ‖O_X‖))) :=
        (continuous_finset_sum_fun (Finset.range K) fun k _ =>
          ((continuous_pow k).div_const _).mul continuous_const).add
          (((continuous_pow K).div_const _).mul continuous_const)
      have h1 : ∫ s in (0 : ℝ)..t, ‖⁅heisenbergEvol H s (h m), O_X⁆‖ ≤
          (∑ k ∈ Finset.range K, t ^ (k + 1) / ((k + 1).factorial : ℝ) * (T^[k] a₀ m)) +
            t ^ (K + 1) / ((K + 1).factorial : ℝ) * (D ^ K * (2 * ‖O_X‖)) := by
        calc ∫ s in (0 : ℝ)..t, ‖⁅heisenbergEvol H s (h m), O_X⁆‖
            ≤ ∫ s in (0 : ℝ)..t,
                ((∑ k ∈ Finset.range K, s ^ k / (k.factorial : ℝ) * (T^[k] a₀ m)) +
                  s ^ K / (K.factorial : ℝ) * (D ^ K * (2 * ‖O_X‖))) :=
              intervalIntegral.integral_mono_on ht (hcont_l.intervalIntegrable 0 t)
                (hcont_r.intervalIntegrable 0 t) fun s hs => hiter K m hmLat s hs.1
          _ = _ := integral_taylor_sum K (fun k => T^[k] a₀ m) (D ^ K * (2 * ‖O_X‖)) t
      have hterm_le : ∀ k ∈ Finset.range K,
          T^[k] a₀ m ≤ D ^ k * (2 * ‖O_X‖) * (Real.exp 1) ^ (k + 1) *
            Real.exp (-(R : ℝ) / (χ : ℝ)) := by
        intro k _
        by_cases hRbig : (k + 1) * χ + 1 ≤ R
        · have hzero : T^[k] a₀ m = 0 := by
            refine iter_eq_zero_of_dist hDiam k m hmLat fun x hx z hz => ?_
            rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hm).2 with ⟨y, hyS, hyY⟩
            have hxy : R ≤ Nat.dist x y := hR x hx y hyY
            have hzy : Nat.dist z y ≤ χ := hDiam m hmLat z hz y hyS
            have htri : Nat.dist x y ≤ Nat.dist x z + Nat.dist z y :=
              Nat.dist.triangle_inequality x z y
            have hmul : (k + 1) * χ = k * χ + χ := by ring
            omega
          rw [hzero]
          positivity
        · have hRle : R ≤ (k + 1) * χ := by omega
          have hRreal : (R : ℝ) / (χ : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
            rw [div_le_iff₀ hχpos]
            exact_mod_cast hRle
          have hone : 1 ≤ (Real.exp 1) ^ (k + 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by
            rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add, Real.one_le_exp_iff, neg_div]
            linarith
          have hpow :=
            (iter_le_pow hMem hDiam (X := X) (by positivity : (0 : ℝ) ≤ 2 * ‖O_X‖) k m hmLat).2
          have hnonneg : 0 ≤ D ^ k * (2 * ‖O_X‖) := by positivity
          calc T^[k] a₀ m ≤ D ^ k * (2 * ‖O_X‖) := hpow
            _ = (D ^ k * (2 * ‖O_X‖)) * 1 := (mul_one _).symm
            _ ≤ (D ^ k * (2 * ‖O_X‖)) *
                  ((Real.exp 1) ^ (k + 1) * Real.exp (-(R : ℝ) / (χ : ℝ))) :=
                mul_le_mul_of_nonneg_left hone hnonneg
            _ = _ := by ring
      have hsum_le : ∑ k ∈ Finset.range K, t ^ (k + 1) / ((k + 1).factorial : ℝ) * (T^[k] a₀ m) ≤
          ∑ k ∈ Finset.range K, t ^ (k + 1) / ((k + 1).factorial : ℝ) *
            (D ^ k * (2 * ‖O_X‖) * (Real.exp 1) ^ (k + 1) * Real.exp (-(R : ℝ) / (χ : ℝ))) :=
        Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (hterm_le k hk) (by positivity)
      linarith
    have hsumN := Finset.sum_le_sum hint_m
    rw [Finset.sum_const, nsmul_eq_mul] at hsumN
    have hNle : 2 * (N.card : ℝ) ≤ (Y.card : ℝ) * D := by
      have h1 : (N.card : ℝ) ≤ (Y.card : ℝ) * (2 * (χ : ℝ) + 1) := by
        exact_mod_cast card_nbr_le hMem hDiam Y
      dsimp [D]
      nlinarith
    have hseries : ∑ k ∈ Finset.range K,
        (liebRobinsonVel χ * t) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤
        Real.exp (liebRobinsonVel χ * t) - 1 := by
      have h1 := Real.sum_le_exp_of_nonneg (mul_nonneg (liebRobinsonVel_pos χ).le ht) (K + 1)
      rw [Finset.sum_range_succ'] at h1
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h1
      linarith
    have hmain_eq :
        2 * ‖O_Y‖ * ((N.card : ℝ) * ∑ k ∈ Finset.range K,
          t ^ (k + 1) / ((k + 1).factorial : ℝ) *
            (D ^ k * (2 * ‖O_X‖) * (Real.exp 1) ^ (k + 1) * Real.exp (-(R : ℝ) / (χ : ℝ)))) =
        (2 * (N.card : ℝ) / D) * (2 * ‖O_X‖ * ‖O_Y‖ * Real.exp (-(R : ℝ) / (χ : ℝ))) *
          ∑ k ∈ Finset.range K, (liebRobinsonVel χ * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hv : liebRobinsonVel χ = Real.exp 1 * D := by
        unfold liebRobinsonVel; dsimp [D]; ring
      rw [hv, mul_pow (Real.exp 1 * D) t, mul_pow (Real.exp 1) D, pow_succ D k]
      field_simp [hDpos.ne']
    have hdiv_le : 2 * (N.card : ℝ) / D ≤ (Y.card : ℝ) := (div_le_iff₀ hDpos).mpr hNle
    have hrem_le :
        2 * ‖O_Y‖ * ((N.card : ℝ) * (t ^ (K + 1) / ((K + 1).factorial : ℝ) *
          (D ^ K * (2 * ‖O_X‖)))) ≤
        (2 * ‖O_Y‖ * (N.card : ℝ) * (2 * ‖O_X‖) * t) * ((D * t) ^ K / (K.factorial : ℝ)) := by
      have hfac : (K.factorial : ℝ) ≤ ((K + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ K)
      have hfac_pos : (0 : ℝ) < (K.factorial : ℝ) := by positivity
      have hinv : (((K + 1).factorial : ℝ))⁻¹ ≤ ((K.factorial : ℝ))⁻¹ :=
        (inv_le_inv₀ (by positivity) hfac_pos).mpr hfac
      have hpow : t ^ (K + 1) * D ^ K = t * (D * t) ^ K := by
        rw [pow_succ, mul_pow D t]; ring
      have hnonneg : 0 ≤ 2 * ‖O_Y‖ * (N.card : ℝ) * (2 * ‖O_X‖) * t * (D * t) ^ K := by
        positivity
      calc 2 * ‖O_Y‖ * ((N.card : ℝ) * (t ^ (K + 1) / ((K + 1).factorial : ℝ) *
              (D ^ K * (2 * ‖O_X‖))))
          = (2 * ‖O_Y‖ * (N.card : ℝ) * (2 * ‖O_X‖) * (t ^ (K + 1) * D ^ K)) *
              (((K + 1).factorial : ℝ))⁻¹ := by
            rw [div_eq_mul_inv]; ring
        _ = (2 * ‖O_Y‖ * (N.card : ℝ) * (2 * ‖O_X‖) * t * (D * t) ^ K) *
              (((K + 1).factorial : ℝ))⁻¹ := by
            rw [hpow]; ring
        _ ≤ (2 * ‖O_Y‖ * (N.card : ℝ) * (2 * ‖O_X‖) * t * (D * t) ^ K) *
              ((K.factorial : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hinv hnonneg
        _ = (2 * ‖O_Y‖ * (N.card : ℝ) * (2 * ‖O_X‖) * t) * ((D * t) ^ K / (K.factorial : ℝ)) := by
            rw [div_eq_mul_inv]; ring
    have hmain_bound :
        (2 * (N.card : ℝ) / D) * (2 * ‖O_X‖ * ‖O_Y‖ * Real.exp (-(R : ℝ) / (χ : ℝ))) *
          ∑ k ∈ Finset.range K, (liebRobinsonVel χ * t) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤
        2 * (Y.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
          (Real.exp (liebRobinsonVel χ * t) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by
      have hv_nn : 0 ≤ liebRobinsonVel χ := (liebRobinsonVel_pos χ).le
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K,
          (liebRobinsonVel χ * t) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
        Finset.sum_nonneg fun k _ => by positivity
      have hcoeff_nn : 0 ≤ 2 * ‖O_X‖ * ‖O_Y‖ * Real.exp (-(R : ℝ) / (χ : ℝ)) := by positivity
      calc (2 * (N.card : ℝ) / D) * (2 * ‖O_X‖ * ‖O_Y‖ * Real.exp (-(R : ℝ) / (χ : ℝ))) *
              ∑ k ∈ Finset.range K, (liebRobinsonVel χ * t) ^ (k + 1) / ((k + 1).factorial : ℝ)
          ≤ (Y.card : ℝ) * (2 * ‖O_X‖ * ‖O_Y‖ * Real.exp (-(R : ℝ) / (χ : ℝ))) *
              ∑ k ∈ Finset.range K, (liebRobinsonVel χ * t) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv_le hcoeff_nn) hsum_nn
        _ ≤ (Y.card : ℝ) * (2 * ‖O_X‖ * ‖O_Y‖ * Real.exp (-(R : ℝ) / (χ : ℝ))) *
              (Real.exp (liebRobinsonVel χ * t) - 1) :=
            mul_le_mul_of_nonneg_left hseries (by positivity)
        _ = 2 * (Y.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
              (Real.exp (liebRobinsonVel χ * t) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by ring
    have hstep1 : ‖⁅heisenbergEvol H t O_Y, O_X⁆‖ ≤
        2 * ‖O_Y‖ * ((N.card : ℝ) * ((∑ k ∈ Finset.range K,
          t ^ (k + 1) / ((k + 1).factorial : ℝ) *
            (D ^ k * (2 * ‖O_X‖) * (Real.exp 1) ^ (k + 1) * Real.exp (-(R : ℝ) / (χ : ℝ)))) +
          t ^ (K + 1) / ((K + 1).factorial : ℝ) * (D ^ K * (2 * ‖O_X‖)))) :=
      hstep0.trans (mul_le_mul_of_nonneg_left hsumN (by positivity))
    rw [mul_add, mul_add] at hstep1
    linarith
  have htend : Tendsto (fun K : ℕ =>
      2 * (Y.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
        (Real.exp (liebRobinsonVel χ * t) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) +
      (2 * ‖O_Y‖ * (N.card : ℝ) * (2 * ‖O_X‖) * t) * ((D * t) ^ K / (K.factorial : ℝ)))
      atTop (𝓝 (2 * (Y.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
        (Real.exp (liebRobinsonVel χ * t) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) +
      (2 * ‖O_Y‖ * (N.card : ℝ) * (2 * ‖O_X‖) * t) * 0)) :=
    tendsto_const_nhds.add ((FloorSemiring.tendsto_pow_div_factorial_atTop (D * t)).const_mul _)
  rw [mul_zero, add_zero] at htend
  exact ge_of_tendsto htend (Eventually.of_forall hle_K)

/-- Negating a geometrically local Hamiltonian preserves geometric locality with the same range. -/
lemma IsGeometricallyLocal.neg {n χ : ℕ} {H : QubitOp n} (hH : IsGeometricallyLocal n χ H) :
    IsGeometricallyLocal n χ (-H) := by
  rcases isGeometricallyLocal_iff.mp hH with ⟨S, h, rfl, hprop⟩
  rw [isGeometricallyLocal_iff]
  refine ⟨S, fun m => -h m, by simp, fun m hm => ?_⟩
  rcases hprop m hm with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, by simpa using h2, h3, h4, h5, h6.neg⟩
  rw [Matrix.IsHermitian, conjTranspose_neg, h1.eq]

/-- The Lieb–Robinson bound (Appendix A, main.tex:L600): for any geometrically local Hamiltonian `H`
of interaction range `χ ≥ 1`, any operators `O_X` and `O_Y` supported on disjoint subsets `X` and
`Y` at minimum distance at least `R`, and any `t : ℝ`,
`‖[e^{i H t} O_Y e^{-i H t}, O_X]‖ ≤ 2 min(|X|, |Y|) ‖O_X‖ ‖O_Y‖ (e^{v |t|} - 1) e^{-R / χ}`
where `v = liebRobinsonVel χ = 2 e (4 χ + 1)`. -/
theorem lieb_robinson_bound {n χ : ℕ} (hχ : 1 ≤ χ)
    {H O_X O_Y : QubitOp n} {X Y : Finset ℕ} {R : ℕ}
    (hH : IsGeometricallyLocal n χ H)
    (hX : SupportedOn n X O_X) (hY : SupportedOn n Y O_Y)
    (hdisj : Disjoint X Y) (hR : ∀ x ∈ X, ∀ y ∈ Y, R ≤ Nat.dist x y)
    (t : ℝ) :
    ‖⁅heisenbergEvol H t O_Y, O_X⁆‖ ≤
      2 * (min X.card Y.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
        (Real.exp (liebRobinsonVel χ * |t|) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by
  have hYbound : ‖⁅heisenbergEvol H t O_Y, O_X⁆‖ ≤
      2 * (Y.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
        (Real.exp (liebRobinsonVel χ * |t|) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      exact lieb_robinson_bound_nonneg_right hχ hH hX hY hdisj hR ht
    · rw [abs_of_nonpos ht, ← heisenbergEvol_neg_ham H t O_Y]
      exact lieb_robinson_bound_nonneg_right hχ hH.neg hX hY hdisj hR (neg_nonneg.mpr ht)
  have hXbound : ‖⁅heisenbergEvol H t O_Y, O_X⁆‖ ≤
      2 * (X.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
        (Real.exp (liebRobinsonVel χ * |t|) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by
    have hsym : ‖⁅heisenbergEvol H t O_Y, O_X⁆‖ = ‖⁅heisenbergEvol (-H) t O_X, O_Y⁆‖ := by
      have h1 := norm_heisenbergEvol hH.isHermitian (-t) ⁅heisenbergEvol H t O_Y, O_X⁆
      rw [heisenbergEvol_lie, ← heisenbergEvol_add_time, neg_add_cancel, heisenbergEvol_zero,
        lie_skew_op, norm_neg] at h1
      rw [← h1]
      have h2 : heisenbergEvol H (-t) O_X = heisenbergEvol (-H) t O_X := by
        simpa using heisenbergEvol_neg_ham (-H) t O_X
      rw [h2]
    rw [hsym]
    have hR' : ∀ y ∈ Y, ∀ x ∈ X, R ≤ Nat.dist y x := fun y hy x hx => by
      rw [Nat.dist_comm]; exact hR x hx y hy
    have hbound : ‖⁅heisenbergEvol (-H) t O_X, O_Y⁆‖ ≤
        2 * (X.card : ℝ) * ‖O_Y‖ * ‖O_X‖ *
          (Real.exp (liebRobinsonVel χ * |t|) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
        exact lieb_robinson_bound_nonneg_right hχ hH.neg hY hX hdisj.symm hR' ht
      · rw [abs_of_nonpos ht, ← heisenbergEvol_neg_ham (-H) t O_X]
        exact lieb_robinson_bound_nonneg_right hχ hH.neg.neg hY hX hdisj.symm hR'
          (neg_nonneg.mpr ht)
    linarith
  rcases le_total X.card Y.card with hXY | hYX
  · rwa [min_eq_left (Nat.cast_le.mpr hXY)]
  · rwa [min_eq_right (Nat.cast_le.mpr hYX)]

/-- Range-zero Lieb–Robinson theorem: when `H` has interaction range `χ = 0` (1-local terms),
operators supported on disjoint regions continue to commute for all `t : ℝ`. -/
theorem lieb_robinson_bound_zero {n : ℕ} {H O_X O_Y : QubitOp n} {X Y : Finset ℕ}
    (hH : IsGeometricallyLocal n 0 H)
    (hX : SupportedOn n X O_X) (hY : SupportedOn n Y O_Y)
    (hdisj : Disjoint X Y) (t : ℝ) :
    ⁅heisenbergEvol H t O_Y, O_X⁆ = 0 := by
  have hnonneg : ∀ {H' : QubitOp n}, IsGeometricallyLocal n 0 H' → ∀ s : ℝ, 0 ≤ s →
      ⁅heisenbergEvol H' s O_Y, O_X⁆ = 0 := by
    intro H' hH' s hs
    rcases isGeometricallyLocal_iff.mp hH' with ⟨S, h, rfl, hprop⟩
    have hHerm : ∀ m ∈ Lattice n, (h m).IsHermitian := fun m hm => (hprop m hm).1
    have hNorm : ∀ m ∈ Lattice n, ‖h m‖ ≤ 1 := fun m hm => (hprop m hm).2.1
    have hMem : ∀ m ∈ Lattice n, m ∈ S m := fun m hm => (hprop m hm).2.2.2.1
    have hDiam : ∀ m ∈ Lattice n, ∀ x ∈ S m, ∀ y ∈ S m, Nat.dist x y ≤ 0 :=
      fun m hm => (hprop m hm).2.2.2.2.1
    have hSupp : ∀ m ∈ Lattice n, SupportedOn n (S m) (h m) :=
      fun m hm => (hprop m hm).2.2.2.2.2
    let H₀ := ∑ m ∈ Lattice n, h m
    let N := (Lattice n).filter (fun m => ¬ Disjoint (S m) Y)
    let T : (ℕ → ℝ) → (ℕ → ℝ) := fun f m =>
      2 * ∑ m' ∈ (Lattice n).filter (fun m' => ¬ Disjoint (S m') (S m)), f m'
    let a₀ : ℕ → ℝ := fun m => if Disjoint (S m) X then 0 else 2 * ‖O_X‖
    have hstep0 := lieb_robinson_integral_step hHerm hSupp hY (O_X := O_X) hs
    dsimp only at hstep0
    rw [lie_eq_zero_of_supportedOn_disjoint hdisj.symm hY hX, norm_zero, zero_add] at hstep0
    have hiter := lieb_robinson_iter hHerm hNorm hMem hDiam hSupp hX
    have hzero_a : ∀ m ∈ N, ∀ k : ℕ, T^[k] a₀ m = 0 := by
      intro m hm k
      refine iter_eq_zero_of_dist hDiam k m (Finset.mem_filter.mp hm).1 fun x hx z hz => ?_
      rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hm).2 with ⟨y, hyS, hyY⟩
      have hzy : Nat.dist z y = 0 :=
        Nat.eq_zero_of_le_zero (hDiam m (Finset.mem_filter.mp hm).1 z hz y hyS)
      have hzeqy : z = y := by unfold Nat.dist at hzy; omega
      subst hzeqy
      have hne : x ≠ z := fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hyY)
      have hpos : 0 < Nat.dist x z := by unfold Nat.dist; omega
      omega
    have hnorm_le_K : ∀ K : ℕ, ‖⁅heisenbergEvol H₀ s O_Y, O_X⁆‖ ≤
        (2 * ‖O_Y‖ * (N.card : ℝ) * (2 * ‖O_X‖) * s) * ((2 * s) ^ K / (K.factorial : ℝ)) := by
      intro K
      have hint_m : ∀ m ∈ N,
          ∫ u in (0 : ℝ)..s, ‖⁅heisenbergEvol H₀ u (h m), O_X⁆‖ ≤
            s ^ (K + 1) / ((K + 1).factorial : ℝ) * (2 ^ K * (2 * ‖O_X‖)) := by
        intro m hm
        have hmLat : m ∈ Lattice n := (Finset.mem_filter.mp hm).1
        have hcont_l : Continuous (fun u => ‖⁅heisenbergEvol H₀ u (h m), O_X⁆‖) :=
          (continuous_lie_fun (continuous_heisenbergEvol H₀ (h m)) continuous_const).norm
        calc ∫ u in (0 : ℝ)..s, ‖⁅heisenbergEvol H₀ u (h m), O_X⁆‖
            ≤ ∫ u in (0 : ℝ)..s, u ^ K / (K.factorial : ℝ) * (2 ^ K * (2 * ‖O_X‖)) := by
              refine intervalIntegral.integral_mono_on hs (hcont_l.intervalIntegrable 0 s)
                ((((continuous_pow K).div_const _).mul continuous_const).intervalIntegrable 0 s)
                fun u hu => ?_
              have hi := hiter K m hmLat u hu.1
              have hsum0 : ∑ k ∈ Finset.range K, u ^ k / (k.factorial : ℝ) * T^[k] a₀ m = 0 :=
                Finset.sum_eq_zero fun k _ => by rw [hzero_a m hm k, mul_zero]
              simpa [T, a₀, H₀, hsum0] using hi
          _ = s ^ (K + 1) / ((K + 1).factorial : ℝ) * (2 ^ K * (2 * ‖O_X‖)) := by
              rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
                integral_pow, zero_pow (Nat.succ_ne_zero K), sub_zero, Nat.factorial_succ,
                Nat.cast_mul, Nat.cast_add, Nat.cast_one]
              field_simp
      have hsumN := Finset.sum_le_sum hint_m
      rw [Finset.sum_const, nsmul_eq_mul] at hsumN
      have h1 := hstep0.trans (mul_le_mul_of_nonneg_left hsumN (by positivity))
      have hfac : (K.factorial : ℝ) ≤ ((K + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ K)
      have hinv : (((K + 1).factorial : ℝ))⁻¹ ≤ ((K.factorial : ℝ))⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).mpr hfac
      have hpow : s ^ (K + 1) * (2 : ℝ) ^ K = s * (2 * s) ^ K := by
        rw [pow_succ, mul_pow]; ring
      have hnn : 0 ≤ 2 * ‖O_Y‖ * (N.card : ℝ) * (2 * ‖O_X‖) * s * (2 * s) ^ K := by positivity
      calc ‖⁅heisenbergEvol H₀ s O_Y, O_X⁆‖
          ≤ 2 * ‖O_Y‖ * ((N.card : ℝ) * (s ^ (K + 1) / ((K + 1).factorial : ℝ) *
              (2 ^ K * (2 * ‖O_X‖)))) := h1
        _ = (2 * ‖O_Y‖ * (N.card : ℝ) * (2 * ‖O_X‖) * (s ^ (K + 1) * (2 : ℝ) ^ K)) *
              (((K + 1).factorial : ℝ))⁻¹ := by
            rw [div_eq_mul_inv]; ring
        _ = (2 * ‖O_Y‖ * (N.card : ℝ) * (2 * ‖O_X‖) * s * (2 * s) ^ K) *
              (((K + 1).factorial : ℝ))⁻¹ := by
            rw [hpow]; ring
        _ ≤ (2 * ‖O_Y‖ * (N.card : ℝ) * (2 * ‖O_X‖) * s * (2 * s) ^ K) *
              ((K.factorial : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hinv hnn
        _ = (2 * ‖O_Y‖ * (N.card : ℝ) * (2 * ‖O_X‖) * s) * ((2 * s) ^ K / (K.factorial : ℝ)) := by
            rw [div_eq_mul_inv]; ring
    have htend : Tendsto (fun K : ℕ =>
        (2 * ‖O_Y‖ * (N.card : ℝ) * (2 * ‖O_X‖) * s) * ((2 * s) ^ K / (K.factorial : ℝ)))
        atTop (𝓝 ((2 * ‖O_Y‖ * (N.card : ℝ) * (2 * ‖O_X‖) * s) * 0)) :=
      (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * s)).const_mul _
    rw [mul_zero] at htend
    have hnorm0 : ‖⁅heisenbergEvol H₀ s O_Y, O_X⁆‖ ≤ 0 :=
      ge_of_tendsto htend (Eventually.of_forall hnorm_le_K)
    exact norm_le_zero_iff.mp hnorm0
  rcases le_total 0 t with ht | ht
  · exact hnonneg hH t ht
  · rw [← heisenbergEvol_neg_ham H t O_Y]
    exact hnonneg hH.neg (-t) (neg_nonneg.mpr ht)

/-- Counterexample witnessing that the Lieb–Robinson bound in Appendix A main.tex:L600 fails without
the disjointness hypothesis `Disjoint X Y`: for `n = 1`, `χ = 1`, `H = 0`, `X = Y = {0}`,
`O_X = σ_x`, `O_Y = σ_z`, and `t = 0`, the left-hand side equals `2` while the right-hand side
vanishes for every choice of constants `c, v : ℝ` and `R : ℕ`. -/
theorem lieb_robinson_non_disjoint_counterexample :
    ∃ (H O_X O_Y : QubitOp 1) (X Y : Finset ℕ) (t : ℝ),
      IsGeometricallyLocal 1 1 H ∧
      SupportedOn 1 X O_X ∧
      SupportedOn 1 Y O_Y ∧
      ∀ (c v : ℝ) (R : ℕ),
        c * (min X.card Y.card : ℝ) * ‖O_X‖ * ‖O_Y‖ *
          (Real.exp (v * |t|) - 1) * Real.exp (-(R : ℝ) / (1 : ℝ)) <
        ‖⁅heisenbergEvol H t O_Y, O_X⁆‖ := by
  have h0 : (0 : ℕ) ∈ Lattice 1 := mem_lattice.mpr (by omega)
  let Ox : QubitOp 1 := singleSitePauli h0 1
  let Oz : QubitOp 1 := singleSitePauli h0 3
  refine ⟨0, Ox, Oz, {0}, {0}, 0, ?_, supportedOn_singleSitePauli h0 1,
    supportedOn_singleSitePauli h0 3, ?_⟩
  · rw [isGeometricallyLocal_iff]
    refine ⟨fun _ => {0}, fun _ => 0, by simp, fun i hi => ?_⟩
    have hi0 : i = 0 := by have := mem_lattice.mp hi; omega
    subst hi0
    refine ⟨Matrix.isHermitian_zero, by simp,
      Finset.singleton_subset_iff.mpr h0, Finset.mem_singleton_self 0, ?_,
      supportedOn_zero (Finset.singleton_subset_iff.mpr h0)⟩
    intro x hx y hy
    simp only [Finset.mem_singleton] at hx hy
    subst hx; subst hy; simp
  · intro c v R
    simp only [abs_zero, mul_zero, Real.exp_zero, sub_self, zero_mul, heisenbergEvol_zero]
    rw [show ⁅Oz, Ox⁆ = (2 * Complex.I) • singleSitePauli h0 2 from lie_singleSitePauli_z_x h0,
      norm_smul, norm_mul, Complex.norm_I, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_one,
      norm_singleSitePauli]
    norm_num

end LiebRobinson

section LightCone

/-- Geometric tail bound: `∑ r ∈ Finset.Ico (R + 1) M, exp (-(r : ℝ) / χ) ≤ χ * exp (-R / χ)`. -/
lemma sum_exp_tail_le {χ : ℕ} (hχ : 1 ≤ χ) (R M : ℕ) :
    ∑ r ∈ Finset.Ico (R + 1) M, Real.exp (-(r : ℝ) / (χ : ℝ)) ≤
      (χ : ℝ) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by
  have hχpos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hχ)
  let q : ℝ := Real.exp (-(1 : ℝ) / (χ : ℝ))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := by
    dsimp [q]
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) hχpos
  by_cases hRM : M ≤ R + 1
  · rw [Finset.Ico_eq_empty_of_le hRM, Finset.sum_empty]
    positivity
  · push Not at hRM
    let K : ℕ := M - (R + 1)
    have hsum_eq : ∑ r ∈ Finset.Ico (R + 1) M, Real.exp (-(r : ℝ) / (χ : ℝ)) =
        Real.exp (-((R + 1 : ℕ) : ℝ) / (χ : ℝ)) * ∑ j ∈ Finset.range K, q ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ => r - (R + 1)) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_Ico] at hr
        rw [Finset.mem_range]
        omega
      · intro r₁ hr₁ r₂ hr₂ h
        rw [Finset.mem_Ico] at hr₁ hr₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨R + 1 + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr
        rw [Finset.mem_Ico] at hr
        dsimp [q]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        have hcast : ((r - (R + 1) : ℕ) : ℝ) = (r : ℝ) - ((R + 1 : ℕ) : ℝ) :=
          Nat.cast_sub hr.1
        rw [hcast]
        ring
    rw [hsum_eq, geom_sum_eq hq_lt1.ne]
    have hgeom_le : (q ^ K - 1) / (q - 1) ≤ (1 - q)⁻¹ := by
      have h1mq : 0 < 1 - q := sub_pos.mpr hq_lt1
      have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq_lt1.ne
      have hnum : 1 - q ^ K ≤ 1 := by linarith [pow_nonneg hq_pos.le K]
      have hrew : (q ^ K - 1) / (q - 1) = (1 - q ^ K) / (1 - q) := by
        field_simp [hq1, h1mq.ne']
        ring
      rw [hrew, div_eq_mul_inv]
      calc (1 - q ^ K) * (1 - q)⁻¹ ≤ 1 * (1 - q)⁻¹ :=
            mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr h1mq.le)
        _ = (1 - q)⁻¹ := one_mul _
    have hratio : Real.exp (-((R + 1 : ℕ) : ℝ) / (χ : ℝ)) * (1 - q)⁻¹ ≤
        (χ : ℝ) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by
      have h1mq : 0 < 1 - q := sub_pos.mpr hq_lt1
      have hsplit : Real.exp (-((R + 1 : ℕ) : ℝ) / (χ : ℝ)) =
          Real.exp (-(R : ℝ) / (χ : ℝ)) * q := by
        dsimp [q]
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      have hinv_pos : (0 : ℝ) < (1 : ℝ) / (χ : ℝ) := div_pos one_pos hχpos
      have hpos_e : 0 < Real.exp ((1 : ℝ) / (χ : ℝ)) - 1 := by
        have := Real.add_one_le_exp ((1 : ℝ) / (χ : ℝ))
        linarith
      have hq_inv : q * (1 - q)⁻¹ = (Real.exp ((1 : ℝ) / (χ : ℝ)) - 1)⁻¹ := by
        have hmul : Real.exp ((1 : ℝ) / (χ : ℝ)) * q = 1 := by
          dsimp [q]; rw [← Real.exp_add]; simp [neg_div]
        field_simp [h1mq.ne', hpos_e.ne']
        linarith
      have hle_chi : (Real.exp ((1 : ℝ) / (χ : ℝ)) - 1)⁻¹ ≤ (χ : ℝ) := by
        have h1 : (1 : ℝ) / (χ : ℝ) ≤ Real.exp ((1 : ℝ) / (χ : ℝ)) - 1 := by
          linarith [Real.add_one_le_exp ((1 : ℝ) / (χ : ℝ))]
        rw [inv_le_comm₀ hpos_e hχpos]
        simpa [one_div] using h1
      rw [hsplit, mul_assoc, hq_inv]
      calc Real.exp (-(R : ℝ) / (χ : ℝ)) * (Real.exp ((1 : ℝ) / (χ : ℝ)) - 1)⁻¹
          ≤ Real.exp (-(R : ℝ) / (χ : ℝ)) * (χ : ℝ) :=
            mul_le_mul_of_nonneg_left hle_chi (Real.exp_pos _).le
        _ = (χ : ℝ) * Real.exp (-(R : ℝ) / (χ : ℝ)) := mul_comm _ _
    exact (mul_le_mul_of_nonneg_left hgeom_le (Real.exp_pos _).le).trans hratio

/-- Light-cone restriction `A_{X, R}` of a geometrically local decomposition `(S, A_term)` to terms
intersecting the `R`-neighborhood of `X` (Section 3, main.tex:L275). -/
def lightConeHam (n : ℕ) (S : ℕ → Finset ℕ) (A_term : ℕ → QubitOp n) (X : Finset ℕ) (R : ℕ) :
    QubitOp n :=
  ∑ i ∈ (Lattice n).filter (fun i => ∃ x ∈ X, ∃ y ∈ S i, Nat.dist x y ≤ R), A_term i

/-- The light-cone Hamiltonian `lightConeHam n S A_term X R` inherits geometric locality with the
same interaction range `χ`. -/
lemma isGeometricallyLocal_lightConeHam {n χ : ℕ} {S : ℕ → Finset ℕ} {A_term : ℕ → QubitOp n}
    (hprop : ∀ i ∈ Lattice n,
      (A_term i).IsHermitian ∧ ‖A_term i‖ ≤ 1 ∧ S i ⊆ Lattice n ∧ i ∈ S i ∧
        (∀ x ∈ S i, ∀ y ∈ S i, Nat.dist x y ≤ χ) ∧ SupportedOn n (S i) (A_term i))
    (X : Finset ℕ) (R : ℕ) :
    IsGeometricallyLocal n χ (lightConeHam n S A_term X R) := by
  classical
  rw [isGeometricallyLocal_iff]
  refine ⟨S, fun i => if ∃ x ∈ X, ∃ y ∈ S i, Nat.dist x y ≤ R then A_term i else 0, ?_, ?_⟩
  · simp [lightConeHam, Finset.sum_filter]
  · intro i hi
    rcases hprop i hi with ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only
    split_ifs
    · exact ⟨h1, h2, h3, h4, h5, h6⟩
    · exact ⟨Matrix.isHermitian_zero, by simp, h3, h4, h5, supportedOn_zero h3⟩

/-- Section 3 light-cone truncation bound (main.tex:L275):
`‖e^{i A s} B_X e^{-i A s} - e^{i A_{X, R} s} B_X e^{-i A_{X, R} s}‖` decays exponentially in `R`
as `4 e χ |X|² ‖B_X‖ s (e^{v s} - 1) e^{-R / χ}` for `0 ≤ s`. -/
theorem norm_heisenbergEvol_sub_lightConeHam {n χ : ℕ} (hχ : 1 ≤ χ)
    {S : ℕ → Finset ℕ} {A_term : ℕ → QubitOp n}
    (hprop : ∀ i ∈ Lattice n,
      (A_term i).IsHermitian ∧ ‖A_term i‖ ≤ 1 ∧ S i ⊆ Lattice n ∧ i ∈ S i ∧
        (∀ x ∈ S i, ∀ y ∈ S i, Nat.dist x y ≤ χ) ∧ SupportedOn n (S i) (A_term i))
    {X : Finset ℕ} {B_X : QubitOp n} (hBX : SupportedOn n X B_X)
    (R : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    let A := ∑ i ∈ Lattice n, A_term i
    let A_XR := lightConeHam n S A_term X R
    ‖heisenbergEvol A s B_X - heisenbergEvol A_XR s B_X‖ ≤
      4 * Real.exp 1 * (χ : ℝ) * (X.card : ℝ) ^ 2 * ‖B_X‖ * s *
        (Real.exp (liebRobinsonVel χ * s) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by
  classical
  intro A A_XR
  have hA_loc : IsGeometricallyLocal n χ A := isGeometricallyLocal_iff.mpr ⟨S, A_term, rfl, hprop⟩
  have hAXR_loc : IsGeometricallyLocal n χ A_XR := isGeometricallyLocal_lightConeHam hprop X R
  have hexp_s_nn : 0 ≤ Real.exp (liebRobinsonVel χ * s) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (liebRobinsonVel_pos χ).le hs))
  by_cases hXe : X = ∅
  · subst hXe
    have hcomm_all : ∀ H : QubitOp n, Commute (timeEvol H (-s)) B_X := fun H =>
      commute_of_supportedOn_disjoint (Finset.disjoint_empty_right _)
        (supportedOn_lattice _) hBX
    have hinv : ∀ H : QubitOp n, heisenbergEvol H s B_X = B_X := fun H => by
      rw [heisenbergEvol_eq_timeEvol, (hcomm_all H).eq, mul_assoc, timeEvol_neg_mul, mul_one]
    rw [hinv A, hinv A_XR, sub_self, norm_zero]
    positivity
  have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXe
  let G : ℝ → QubitOp n := fun u => heisenbergEvol A (s - u) (heisenbergEvol A_XR u B_X)
  have hG0 : G 0 = heisenbergEvol A s B_X := by simp [G]
  have hGs : G s = heisenbergEvol A_XR s B_X := by simp [G]
  have hG_deriv : ∀ u, HasDerivAt G
      ((-Complex.I) • heisenbergEvol A (s - u) ⁅A - A_XR, heisenbergEvol A_XR u B_X⁆) u := by
    intro u
    let V : ℝ → QubitOp n := fun v => heisenbergEvol A_XR v B_X
    have hV : HasDerivAt V (Complex.I • ⁅A_XR, V u⁆) u := hasDerivAt_heisenbergEvol A_XR B_X u
    have hL : HasDerivAt (fun v => timeEvol A (v - s))
        (timeEvol A (u - s) * (-Complex.I • A)) u := by
      have hfun : (fun v => timeEvol A (v - s)) = fun v => timeEvol A (-s) * timeEvol A v :=
        funext fun v => by rw [← timeEvol_add, neg_add_eq_sub]
      rw [hfun]
      have h := (hasDerivAt_timeEvol_right A u).const_mul (timeEvol A (-s))
      convert h using 1
      rw [← mul_assoc, ← timeEvol_add, neg_add_eq_sub]
    have hR : HasDerivAt (fun v => timeEvol A (s - v))
        ((Complex.I • A) * timeEvol A (s - u)) u := by
      have hfun : (fun v => timeEvol A (s - v)) = fun v => timeEvol A (-v) * timeEvol A s :=
        funext fun v => by rw [← timeEvol_add, neg_add_eq_sub]
      rw [hfun]
      have h := (hasDerivAt_timeEvol_neg A u).mul_const (timeEvol A s)
      convert h using 1
      rw [mul_assoc, ← timeEvol_add, neg_add_eq_sub]
    have hGfun : G = fun v => timeEvol A (v - s) * V v * timeEvol A (s - v) :=
      funext fun v => by simp [G, V, heisenbergEvol_eq_timeEvol, neg_sub]
    rw [hGfun]
    convert ((hL.mul hV).mul hR) using 1
    simp only [Pi.mul_apply, V, heisenbergEvol_eq_timeEvol, neg_sub, Ring.lie_def, sub_mul,
      mul_sub, add_mul, smul_sub, smul_mul_assoc, mul_smul_comm, neg_smul, neg_mul, mul_neg,
      ← mul_assoc]
    abel
  have hG'_cont : Continuous (fun u =>
      (-Complex.I) • heisenbergEvol A (s - u) ⁅A - A_XR, heisenbergEvol A_XR u B_X⁆) := by
    have h1 : Continuous (fun u => timeEvol A (u - s)) :=
      (continuous_timeEvol A).comp (continuous_id.sub continuous_const)
    have h2 : Continuous (fun u => timeEvol A (s - u)) :=
      (continuous_timeEvol A).comp (continuous_const.sub continuous_id)
    have hlie : Continuous (fun u => ⁅A - A_XR, heisenbergEvol A_XR u B_X⁆) :=
      continuous_lie_fun continuous_const (continuous_heisenbergEvol A_XR B_X)
    have hconj : Continuous (fun u =>
        heisenbergEvol A (s - u) ⁅A - A_XR, heisenbergEvol A_XR u B_X⁆) := by
      have hfun : (fun u => heisenbergEvol A (s - u) ⁅A - A_XR, heisenbergEvol A_XR u B_X⁆) =
          fun u => timeEvol A (u - s) * ⁅A - A_XR, heisenbergEvol A_XR u B_X⁆ *
            timeEvol A (s - u) :=
        funext fun u => by simp [heisenbergEvol_eq_timeEvol, neg_sub]
      rw [hfun]
      exact (h1.mul hlie).mul h2
    exact hconj.const_smul (-Complex.I)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun u _ => hG_deriv u) (hG'_cont.intervalIntegrable 0 s)
  let Far : Finset ℕ := (Lattice n).filter (fun i => ∀ x ∈ X, ∀ y ∈ S i, R < Nat.dist x y)
  have hA_diff : A - A_XR = ∑ i ∈ Far, A_term i := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Lattice n)
      (fun i => ∃ x ∈ X, ∃ y ∈ S i, Nat.dist x y ≤ R) A_term).symm
    have hnot : (Lattice n).filter (fun i => ¬ ∃ x ∈ X, ∃ y ∈ S i, Nat.dist x y ≤ R) = Far := by
      ext i
      simp [Far]
    rw [hnot] at hsplit
    exact sub_eq_of_eq_add' hsplit
  have hFar_cont : Continuous (fun u =>
      ∑ i ∈ Far, ‖⁅heisenbergEvol A_XR u B_X, A_term i⁆‖) :=
    continuous_finset_sum_fun Far fun i _ =>
      (continuous_lie_fun (continuous_heisenbergEvol A_XR B_X) continuous_const).norm
  have hnorm_diff : ‖heisenbergEvol A s B_X - heisenbergEvol A_XR s B_X‖ ≤
      ∫ u in (0 : ℝ)..s, ∑ i ∈ Far, ‖⁅heisenbergEvol A_XR u B_X, A_term i⁆‖ := by
    rw [← hG0, ← hGs, ← neg_sub (G s), norm_neg, ← hftc]
    calc ‖∫ u in (0 : ℝ)..s,
            (-Complex.I) • heisenbergEvol A (s - u) ⁅A - A_XR, heisenbergEvol A_XR u B_X⁆‖
        ≤ ∫ u in (0 : ℝ)..s,
            ‖(-Complex.I) • heisenbergEvol A (s - u) ⁅A - A_XR, heisenbergEvol A_XR u B_X⁆‖ :=
          intervalIntegral.norm_integral_le_integral_norm hs
      _ ≤ ∫ u in (0 : ℝ)..s, ∑ i ∈ Far, ‖⁅heisenbergEvol A_XR u B_X, A_term i⁆‖ := by
          refine intervalIntegral.integral_mono_on hs (hG'_cont.norm.intervalIntegrable 0 s)
            (hFar_cont.intervalIntegrable 0 s) ?_
          intro u _
          rw [norm_smul, norm_neg, Complex.norm_I, one_mul,
            norm_heisenbergEvol hA_loc.isHermitian, hA_diff]
          have hsum_lie : ⁅∑ i ∈ Far, A_term i, heisenbergEvol A_XR u B_X⁆ =
              ∑ i ∈ Far, ⁅A_term i, heisenbergEvol A_XR u B_X⁆ := by
            rw [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => (Ring.lie_def _ _).symm
          rw [hsum_lie]
          calc ‖∑ i ∈ Far, ⁅A_term i, heisenbergEvol A_XR u B_X⁆‖
              ≤ ∑ i ∈ Far, ‖⁅A_term i, heisenbergEvol A_XR u B_X⁆‖ := norm_sum_le _ _
            _ = ∑ i ∈ Far, ‖⁅heisenbergEvol A_XR u B_X, A_term i⁆‖ := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [lie_skew_op, norm_neg]
  have hχpos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hχ)
  have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) s,
      ∑ i ∈ Far, ‖⁅heisenbergEvol A_XR u B_X, A_term i⁆‖ ≤
        4 * Real.exp 1 * (χ : ℝ) * (X.card : ℝ) ^ 2 * ‖B_X‖ *
          (Real.exp (liebRobinsonVel χ * s) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by
    intro u hu
    let dX : ℕ → ℕ := fun i => (X.image (fun x => Nat.dist x i)).min' (hXne.image _)
    have hdX_gt : ∀ i ∈ Far, R < dX i := by
      intro i hi
      have hmem : dX i ∈ X.image (fun x => Nat.dist x i) := Finset.min'_mem _ _
      rcases Finset.mem_image.mp hmem with ⟨x, hxX, hxeq⟩
      rw [← hxeq]
      exact (Finset.mem_filter.mp hi).2 x hxX i (hprop i (Finset.mem_filter.mp hi).1).2.2.2.1
    have hdX_le : ∀ i ∈ Far, ∀ x ∈ X, ∀ y ∈ S i, dX i - χ ≤ Nat.dist x y := by
      intro i hi x hx y hy
      have hle : dX i ≤ Nat.dist x i :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      have hdi : Nat.dist y i ≤ χ :=
        (hprop i (Finset.mem_filter.mp hi).1).2.2.2.2.1 y hy i
          (hprop i (Finset.mem_filter.mp hi).1).2.2.2.1
      have htri : Nat.dist x i ≤ Nat.dist x y + Nat.dist y i :=
        Nat.dist.triangle_inequality x y i
      omega
    have hterm_le : ∀ i ∈ Far,
        ‖⁅heisenbergEvol A_XR u B_X, A_term i⁆‖ ≤
          2 * (X.card : ℝ) * ‖B_X‖ * (Real.exp (liebRobinsonVel χ * s) - 1) *
            Real.exp 1 * Real.exp (-(dX i : ℝ) / (χ : ℝ)) := by
      intro i hi
      have hiLat : i ∈ Lattice n := (Finset.mem_filter.mp hi).1
      have hdisj : Disjoint (S i) X := by
        rw [Finset.disjoint_left]
        intro y hyS hyX
        have hgt := (Finset.mem_filter.mp hi).2 y hyX y hyS
        simp at hgt
      have hR_i : ∀ y ∈ S i, ∀ x ∈ X, dX i - χ ≤ Nat.dist y x := fun y hy x hx => by
        rw [Nat.dist_comm]; exact hdX_le i hi x hx y hy
      have hlr := lieb_robinson_bound hχ hAXR_loc (hprop i hiLat).2.2.2.2.2 hBX hdisj hR_i u
      rw [abs_of_nonneg hu.1] at hlr
      have hmin : (min (S i).card X.card : ℝ) ≤ (X.card : ℝ) := by
        exact_mod_cast min_le_right (S i).card X.card
      have hnormA : ‖A_term i‖ ≤ 1 := (hprop i hiLat).2.1
      have hexp_u : Real.exp (liebRobinsonVel χ * u) - 1 ≤
          Real.exp (liebRobinsonVel χ * s) - 1 := by
        have hmono : liebRobinsonVel χ * u ≤ liebRobinsonVel χ * s :=
          mul_le_mul_of_nonneg_left hu.2 (liebRobinsonVel_pos χ).le
        linarith [Real.exp_le_exp.mpr hmono]
      have hexp_d : Real.exp (-((dX i - χ : ℕ) : ℝ) / (χ : ℝ)) ≤
          Real.exp 1 * Real.exp (-(dX i : ℝ) / (χ : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsub : (dX i : ℝ) - (χ : ℝ) ≤ ((dX i - χ : ℕ) : ℝ) := by
          by_cases hle : χ ≤ dX i
          · rw [Nat.cast_sub hle]
          · push Not at hle
            have : dX i - χ = 0 := Nat.sub_eq_zero_of_le hle.le
            rw [this, Nat.cast_zero]
            have : (dX i : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hle.le
            linarith
        have hdiv : -((dX i - χ : ℕ) : ℝ) / (χ : ℝ) ≤ -((dX i : ℝ) - (χ : ℝ)) / (χ : ℝ) := by
          apply div_le_div_of_nonneg_right _ hχpos.le
          linarith
        have heq : -((dX i : ℝ) - (χ : ℝ)) / (χ : ℝ) = 1 + -(dX i : ℝ) / (χ : ℝ) := by
          field_simp [hχpos.ne']; ring
        linarith
      have hnn1 : 0 ≤ Real.exp (liebRobinsonVel χ * u) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (liebRobinsonVel_pos χ).le hu.1))
      calc ‖⁅heisenbergEvol A_XR u B_X, A_term i⁆‖
          ≤ 2 * (min (S i).card X.card : ℝ) * ‖A_term i‖ * ‖B_X‖ *
              (Real.exp (liebRobinsonVel χ * u) - 1) *
              Real.exp (-((dX i - χ : ℕ) : ℝ) / (χ : ℝ)) := hlr
        _ ≤ 2 * (X.card : ℝ) * 1 * ‖B_X‖ *
              (Real.exp (liebRobinsonVel χ * s) - 1) *
              (Real.exp 1 * Real.exp (-(dX i : ℝ) / (χ : ℝ))) := by
            have h1 : 2 * (min (S i).card X.card : ℝ) * ‖A_term i‖ ≤ 2 * (X.card : ℝ) * 1 := by
              nlinarith [norm_nonneg (A_term i)]
            have h2 : 2 * (min (S i).card X.card : ℝ) * ‖A_term i‖ * ‖B_X‖ ≤
                2 * (X.card : ℝ) * 1 * ‖B_X‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg B_X)
            have h3 := mul_le_mul h2 hexp_u hnn1 (by positivity)
            exact mul_le_mul h3 hexp_d (Real.exp_pos _).le (by positivity)
        _ = 2 * (X.card : ℝ) * ‖B_X‖ * (Real.exp (liebRobinsonVel χ * s) - 1) *
              Real.exp 1 * Real.exp (-(dX i : ℝ) / (χ : ℝ)) := by ring
    let M : ℕ := (Far.image dX).sup id + 1
    have hsum_exp : ∑ i ∈ Far, Real.exp (-(dX i : ℝ) / (χ : ℝ)) ≤
        2 * (X.card : ℝ) * (χ : ℝ) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by
      have hfiber : ∑ i ∈ Far, Real.exp (-(dX i : ℝ) / (χ : ℝ)) =
          ∑ r ∈ Finset.Ico (R + 1) M,
            ∑ i ∈ Far.filter (fun i => dX i = r), Real.exp (-(r : ℝ) / (χ : ℝ)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := Far) (t := Finset.Ico (R + 1) M) (g := dX)]
        · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.mp hi).2]
        · intro i hi
          rw [Finset.mem_Ico]
          refine ⟨hdX_gt i hi, Nat.lt_succ_of_le ?_⟩
          exact Finset.le_sup (f := id) (Finset.mem_image_of_mem dX hi)
      rw [hfiber]
      have hcard_fiber : ∀ r, (Far.filter (fun i => dX i = r)).card ≤ 2 * X.card := by
        intro r
        have hsub : Far.filter (fun i => dX i = r) ⊆
            X.biUnion (fun x => (Lattice n).filter (fun i => Nat.dist x i = r)) := by
          intro i hi
          rw [Finset.mem_filter] at hi
          have hmem : dX i ∈ X.image (fun x => Nat.dist x i) := Finset.min'_mem _ _
          rcases Finset.mem_image.mp hmem with ⟨x, hxX, hxeq⟩
          rw [Finset.mem_biUnion]
          refine ⟨x, hxX, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi.1).1, ?_⟩⟩
          exact hxeq.trans hi.2
        calc (Far.filter (fun i => dX i = r)).card
            ≤ (X.biUnion (fun x => (Lattice n).filter (fun i => Nat.dist x i = r))).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ x ∈ X, ((Lattice n).filter (fun i => Nat.dist x i = r)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ X, 2 := Finset.sum_le_sum fun x _ => card_filter_dist_eq_le_two n x r
          _ = 2 * X.card := by simp [mul_comm]
      calc ∑ r ∈ Finset.Ico (R + 1) M,
            ∑ _i ∈ Far.filter (fun i => dX i = r), Real.exp (-(r : ℝ) / (χ : ℝ))
          = ∑ r ∈ Finset.Ico (R + 1) M,
              ((Far.filter (fun i => dX i = r)).card : ℝ) * Real.exp (-(r : ℝ) / (χ : ℝ)) := by
            refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ Finset.Ico (R + 1) M,
              (2 * (X.card : ℝ)) * Real.exp (-(r : ℝ) / (χ : ℝ)) := by
            refine Finset.sum_le_sum fun r _ =>
              mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact_mod_cast hcard_fiber r
        _ = 2 * (X.card : ℝ) * ∑ r ∈ Finset.Ico (R + 1) M, Real.exp (-(r : ℝ) / (χ : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * (X.card : ℝ) * ((χ : ℝ) * Real.exp (-(R : ℝ) / (χ : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_exp_tail_le hχ R M) (by positivity)
        _ = 2 * (X.card : ℝ) * (χ : ℝ) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by ring
    calc ∑ i ∈ Far, ‖⁅heisenbergEvol A_XR u B_X, A_term i⁆‖
        ≤ ∑ i ∈ Far,
            2 * (X.card : ℝ) * ‖B_X‖ * (Real.exp (liebRobinsonVel χ * s) - 1) *
              Real.exp 1 * Real.exp (-(dX i : ℝ) / (χ : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = (2 * (X.card : ℝ) * ‖B_X‖ * (Real.exp (liebRobinsonVel χ * s) - 1) * Real.exp 1) *
            ∑ i ∈ Far, Real.exp (-(dX i : ℝ) / (χ : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ (2 * (X.card : ℝ) * ‖B_X‖ * (Real.exp (liebRobinsonVel χ * s) - 1) * Real.exp 1) *
            (2 * (X.card : ℝ) * (χ : ℝ) * Real.exp (-(R : ℝ) / (χ : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_exp (by positivity)
      _ = 4 * Real.exp 1 * (χ : ℝ) * (X.card : ℝ) ^ 2 * ‖B_X‖ *
            (Real.exp (liebRobinsonVel χ * s) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by ring
  calc ‖heisenbergEvol A s B_X - heisenbergEvol A_XR s B_X‖
      ≤ ∫ u in (0 : ℝ)..s, ∑ i ∈ Far, ‖⁅heisenbergEvol A_XR u B_X, A_term i⁆‖ := hnorm_diff
    _ ≤ ∫ _u in (0 : ℝ)..s,
          (4 * Real.exp 1 * (χ : ℝ) * (X.card : ℝ) ^ 2 * ‖B_X‖ *
            (Real.exp (liebRobinsonVel χ * s) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ))) :=
        intervalIntegral.integral_mono_on hs (hFar_cont.intervalIntegrable 0 s)
          (continuous_const.intervalIntegrable 0 s) hpoint
    _ = 4 * Real.exp 1 * (χ : ℝ) * (X.card : ℝ) ^ 2 * ‖B_X‖ * s *
          (Real.exp (liebRobinsonVel χ * s) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring

end LightCone

end Papers.arxiv_2404_02966

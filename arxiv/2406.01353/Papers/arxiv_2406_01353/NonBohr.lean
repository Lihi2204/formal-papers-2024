module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos Frantzikinakis, Bernard Host, Bryna
   Kra, "Bohr recurrence and density of non-lacunary semigroups of ℕ", arXiv:2406.01353,
   https://arxiv.org/abs/2406.01353, DOI: https://doi.org/10.1090/proc/17006. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Torus.KroneckerApprox
public import PaperLib.NumberTheory.Equidistribution.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Lp.WithLp

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Non-Bohr Recurrence and Failure of Higher-Dimensional Density

This module provides an elementary, self-contained formalization of Maucourant's construction
of $\mathbb{Q}$-linearly independent frequency vectors whose multiplicative-semigroup orbits
avoid a neighborhood of $0$ on the unit additive torus, together with the resulting non-Bohr
recurrence and higher-dimensional non-density counterexamples from `arxiv-2406.01353`:

- Metric bridges connecting the supremum distance to $0$ on `UnitAddTorus (Fin d)`, coordinatewise
  nearest-integer distance `Real.distInt`, and Euclidean (`WithLp 2`) distance to $\mathbb{Z}^d$.
- Elementary proof of Maucourant's Diophantine lemma on $\mathbb{R}^{2\ell}$: for any $\ell \ge 1$,
  bases $p_0, \dots, p_{\ell-1} \ge 2$, and $\delta > 0$, there exists $y \in \mathbb{R}^{2\ell}$
  which is non-resonant modulo $\mathbb{Z}^{2\ell}$ (equivalently $1, y_0, \dots, y_{2\ell-1}$ are
  $\mathbb{Q}$-linearly independent) such that for all but finitely many $n \in \mathbb{N}_+^\ell$,
  some coordinate $j$ satisfies $\{(\prod_i p_i^{n_i}) y_j\} \le \delta$.
- Non-Bohr recurrence for totally ergodic rotations in dimension $4$ along
  $\{2^m 3^n : m, n \in \mathbb{N}_+\}$ (in supremum torus metric, coordinatewise nearest-integer
  distance, and Euclidean $\ell^2$ distance to $\mathbb{Z}^4$) and in dimension $2\ell$ along
  $\{\prod_{i=0}^{\ell-1} p_i^{n_i} : n_i \in \mathbb{N}_+\}$.
- Failure of the $4$-dimensional Weyl-type density extension for linear polynomial tuples on
  $\mathbb{T}^4$ along $\{2^m 3^n : m, n \in \mathbb{N}_+\}$.

## Main declarations

- `Papers.arxiv_2406_01353.dist_torusMk_zero_eq_ciSup_distInt`,
  `Papers.arxiv_2406_01353.distInt_le_dist_torusMk_zero`,
  `Papers.arxiv_2406_01353.dist_torusMk_zero_le_infDist_toLp`: metric bridges connecting the
  supremum distance to $0$ on `UnitAddTorus`, coordinatewise `Real.distInt`, and Euclidean
  distance to $\mathbb{Z}^d$.
- `Papers.arxiv_2406_01353.exists_isNonResonantModZ_eventually_fract_mul_le`: elementary proof of
  Maucourant's lemma on $\mathbb{R}^{2\ell}$.
- `Papers.arxiv_2406_01353.exists_nonBohrRecurrence_two_three_fin4`,
  `Papers.arxiv_2406_01353.exists_nonBohrRecurrence_two_three_fin4_distInt`,
  `Papers.arxiv_2406_01353.exists_nonBohrRecurrence_two_three_fin4_euclidean`: non-Bohr recurrence
  of $\{2^m 3^n : m, n \in \mathbb{N}_+\}$ for a totally ergodic rotation on $\mathbb{T}^4$.
- `Papers.arxiv_2406_01353.exists_nonBohrRecurrence_mulGen_fin_two_mul`,
  `Papers.arxiv_2406_01353.exists_nonBohrRecurrence_mulGen_fin_two_mul_euclidean`: non-Bohr
  recurrence of $\{\prod_{i=0}^{\ell-1} p_i^{n_i} : n_i \in \mathbb{N}_+\}$ for a totally ergodic
  rotation on $\mathbb{T}^{2\ell}$.
- `Papers.arxiv_2406_01353.exists_not_dense_poly_tuple_two_three_fin4`: failure of
  $4$-dimensional polynomial orbit density along $\{2^m 3^n : m, n \in \mathbb{N}_+\}$.

## Source correspondence

Corresponds to `main.tex`:

- Section 1.3 (`\label{SS:DensityFW}`, lines 219--227):
  `Papers.arxiv_2406_01353.exists_not_dense_poly_tuple_two_three_fin4`.
- Section 3.2 (`\label{S:NonBohr}`, lines 369--378):
  `Papers.arxiv_2406_01353.exists_isNonResonantModZ_eventually_fract_mul_le`,
  `Papers.arxiv_2406_01353.exists_nonBohrRecurrence_two_three_fin4`,
  `Papers.arxiv_2406_01353.exists_nonBohrRecurrence_two_three_fin4_distInt`,
  `Papers.arxiv_2406_01353.exists_nonBohrRecurrence_two_three_fin4_euclidean`.
- Section 3.2 (`\label{S:NonBohr}`, lines 380--384):
  `Papers.arxiv_2406_01353.exists_nonBohrRecurrence_mulGen_fin_two_mul`,
  `Papers.arxiv_2406_01353.exists_nonBohrRecurrence_mulGen_fin_two_mul_euclidean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_01353

open UnitAddTorus

section MetricBridges

private lemma dist_torusMk_zero_coord (x : ℝ) :
    dist (x : UnitAddCircle) 0 = Real.distInt x := by
  rw [dist_zero_right, AddCircle.norm_eq]
  simp [Real.distInt_def]

/-- For a nonempty finite index type `ι`, the distance from `torusMk z` to `0` in `UnitAddTorus ι`
equals the supremum of the coordinatewise nearest-integer distances `Real.distInt (z j)`. -/
theorem dist_torusMk_zero_eq_ciSup_distInt {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) :
    dist (torusMk z) 0 = ⨆ j : ι, Real.distInt (z j) := by
  refine le_antisymm ?_ ?_
  · rw [dist_pi_le_iff (le_ciSup_of_le (f := fun j : ι ↦ Real.distInt (z j))
      (Set.finite_range fun j : ι ↦ Real.distInt (z j)).bddAbove
      (Classical.arbitrary ι) (Real.distInt_nonneg _))]
    intro j
    rw [Pi.zero_apply, torusMk_apply, dist_torusMk_zero_coord]
    exact le_ciSup (f := fun j : ι ↦ Real.distInt (z j))
      (Set.finite_range fun j : ι ↦ Real.distInt (z j)).bddAbove j
  · refine ciSup_le fun j ↦ ?_
    rw [← dist_torusMk_zero_coord, ← torusMk_apply z j]
    exact dist_le_pi_dist (torusMk z) 0 j

/-- For every `z : Fin d → ℝ` and `j : Fin d`, the coordinatewise nearest-integer distance
`Real.distInt (z j)` is bounded above by `dist (torusMk z) 0`. -/
theorem distInt_le_dist_torusMk_zero {d : ℕ} (z : Fin d → ℝ) (j : Fin d) :
    Real.distInt (z j) ≤ dist (torusMk z) 0 := by
  rw [← dist_torusMk_zero_coord, ← torusMk_apply z j]
  exact dist_le_pi_dist (torusMk z) 0 j

/-- The supremum distance `dist (torusMk z) 0` on `UnitAddTorus (Fin d)` is bounded above by the
Euclidean (`WithLp 2`) distance from `z` to the integer lattice `ℤ^d`. -/
theorem dist_torusMk_zero_le_infDist_toLp {d : ℕ} (z : Fin d → ℝ) :
    dist (torusMk z) 0 ≤
      Metric.infDist (WithLp.toLp 2 z)
        (Set.range fun k : Fin d → ℤ ↦ WithLp.toLp 2 fun j ↦ (k j : ℝ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : torusMk z = 0 := Subsingleton.elim _ _
    rw [hzero, dist_self]
    exact Metric.infDist_nonneg
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Metric.le_infDist (Set.range_nonempty _)]
  rintro _ ⟨k, rfl⟩
  rw [dist_torusMk_zero_eq_ciSup_distInt]
  refine ciSup_le fun j ↦ ?_
  calc
    Real.distInt (z j) ≤ |z j - (k j : ℝ)| := Real.distInt_le_abs_sub_int (z j) (k j)
    _ = ‖(WithLp.toLp 2 z - WithLp.toLp 2 fun i ↦ (k i : ℝ)) j‖ := by
      simp [Real.norm_eq_abs]
    _ ≤ ‖WithLp.toLp 2 z - WithLp.toLp 2 fun i ↦ (k i : ℝ)‖ :=
      PiLp.norm_apply_le _ j
    _ = dist (WithLp.toLp 2 z) (WithLp.toLp 2 fun i ↦ (k i : ℝ)) := by
      rw [dist_eq_norm]

end MetricBridges

section MaucourantConstruction

private def lacunaryExp (ℓ P C : ℕ) : ℕ → ℕ
  | 0 => C
  | m + 1 => (m + 2 + ℓ) * P * lacunaryExp ℓ P C m + C

private lemma lacunaryExp_ge_const (ℓ P C : ℕ) (m : ℕ) : C ≤ lacunaryExp ℓ P C m := by
  cases m with
  | zero => exact le_rfl
  | succ m => exact Nat.le_add_left C _

private lemma lacunaryExp_succ_sub_ge (ℓ P C : ℕ) (hP : 2 ≤ P) (m : ℕ) :
    lacunaryExp ℓ P C m + C ≤ lacunaryExp ℓ P C (m + 1) := by
  dsimp [lacunaryExp]
  have h1 : 1 ≤ (m + 2 + ℓ) * P := by nlinarith
  have hmul : lacunaryExp ℓ P C m ≤ (m + 2 + ℓ) * P * lacunaryExp ℓ P C m :=
    Nat.le_mul_of_pos_left _ h1
  omega

private lemma lacunaryExp_strictMono (ℓ P C : ℕ) (hP : 2 ≤ P) (hC : 2 ≤ C) :
    StrictMono (lacunaryExp ℓ P C) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    have := lacunaryExp_succ_sub_ge ℓ P C hP m
    omega

private lemma lacunaryExp_ge_mul_add (ℓ P C : ℕ) (hP : 2 ≤ P) (m : ℕ) :
    ℓ * lacunaryExp ℓ P C m + C ≤ lacunaryExp ℓ P C (m + 1) := by
  dsimp [lacunaryExp]
  have hle : ℓ ≤ (m + 2 + ℓ) * P := by nlinarith
  have hmul : ℓ * lacunaryExp ℓ P C m ≤ (m + 2 + ℓ) * P * lacunaryExp ℓ P C m :=
    Nat.mul_le_mul_right _ hle
  omega

private lemma lacunaryExp_succ_ge_P_mul_add (ℓ P C : ℕ) (hP : 2 ≤ P) (hC : 2 ≤ C) (m : ℕ) :
    P * lacunaryExp ℓ P C m + (m + 1) ≤ lacunaryExp ℓ P C (m + 1) := by
  dsimp [lacunaryExp]
  have hWm : 2 ≤ lacunaryExp ℓ P C m := le_trans hC (lacunaryExp_ge_const ℓ P C m)
  have h2 : m + 1 ≤ (m + 1 + ℓ) * (P * lacunaryExp ℓ P C m) :=
    le_trans (Nat.le_add_right (m + 1) ℓ) (Nat.le_mul_of_pos_right _ (by nlinarith))
  have h3 : P * lacunaryExp ℓ P C m + (m + 1 + ℓ) * (P * lacunaryExp ℓ P C m) =
      (m + 2 + ℓ) * P * lacunaryExp ℓ P C m := by ring
  omega

private lemma lacunary_summable {b : ℕ} (hb : 2 ≤ b) (W : ℕ → ℕ)
    (hW : ∀ m, W m + 1 ≤ W (m + 1)) (f : ℕ → ℕ) (hf : StrictMono f) :
    Summable fun k : ℕ ↦ ((b : ℝ) ^ W (f k))⁻¹ := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hW_ge : ∀ m, m ≤ W m := fun m ↦ by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => have := hW m; omega
  have hgeom : Summable fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hgeom
  rw [inv_pow]
  have hk_le : k ≤ W (f k) := le_trans (hf.id_le k) (hW_ge (f k))
  have hpow : (2 : ℝ) ^ k ≤ (b : ℝ) ^ W (f k) :=
    le_trans (pow_le_pow_right₀ (by norm_num) hk_le) (pow_le_pow_left₀ (by norm_num) hbR _)
  exact inv_anti₀ (by positivity) hpow

private lemma tsum_inv_pow_lacunary_le {b : ℕ} (hb : 2 ≤ b) (W : ℕ → ℕ)
    (hW : ∀ m, W m + 1 ≤ W (m + 1)) (m₀ : ℕ) :
    ∑' k : ℕ, ((b : ℝ) ^ W (m₀ + k))⁻¹ ≤ 2 * ((b : ℝ) ^ W m₀)⁻¹ := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < b := by linarith
  have hWadd : ∀ k, W m₀ + k ≤ W (m₀ + k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hW (m₀ + k)
      have heq : m₀ + (k + 1) = m₀ + k + 1 := by omega
      rw [heq]; omega
  have hsum_lhs : Summable fun k : ℕ ↦ ((b : ℝ) ^ W (m₀ + k))⁻¹ :=
    lacunary_summable hb W hW (fun k ↦ m₀ + k) (strictMono_id.const_add m₀)
  have hsum_rhs : Summable fun k : ℕ ↦ ((b : ℝ) ^ W m₀)⁻¹ * ((2 : ℝ)⁻¹) ^ k :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hle : ∀ k : ℕ, ((b : ℝ) ^ W (m₀ + k))⁻¹ ≤ ((b : ℝ) ^ W m₀)⁻¹ * ((2 : ℝ)⁻¹) ^ k := by
    intro k
    rw [inv_pow, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    calc
      (b : ℝ) ^ W m₀ * (2 : ℝ) ^ k ≤ (b : ℝ) ^ W m₀ * (b : ℝ) ^ k := by gcongr
      _ = (b : ℝ) ^ (W m₀ + k) := by rw [pow_add]
      _ ≤ (b : ℝ) ^ W (m₀ + k) := pow_le_pow_right₀ (by linarith) (hWadd k)
  calc
    ∑' k : ℕ, ((b : ℝ) ^ W (m₀ + k))⁻¹
      ≤ ∑' k : ℕ, ((b : ℝ) ^ W m₀)⁻¹ * ((2 : ℝ)⁻¹) ^ k :=
        hsum_lhs.tsum_le_tsum hle hsum_rhs
    _ = ((b : ℝ) ^ W m₀)⁻¹ * ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ k := tsum_mul_left
    _ = ((b : ℝ) ^ W m₀)⁻¹ * (1 - (2 : ℝ)⁻¹)⁻¹ := by
        rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    _ = 2 * ((b : ℝ) ^ W m₀)⁻¹ := by ring

private lemma tsum_fin_two_mul_eq_tsum_nat {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (g : ℕ → ℝ) (hg : Summable g) :
    ∑ t : Fin (2 * ℓ), ∑' k : ℕ, g (2 * ℓ * k + t.1) = ∑' u : ℕ, g u := by
  have h2ℓ : 0 < 2 * ℓ := by omega
  let e : Fin (2 * ℓ) × ℕ ≃ ℕ :=
    { toFun := fun p ↦ 2 * ℓ * p.2 + p.1.1
      invFun := fun u ↦ (⟨u % (2 * ℓ), Nat.mod_lt u h2ℓ⟩, u / (2 * ℓ))
      left_inv := fun ⟨⟨r, hr⟩, k⟩ ↦ by
        ext
        · simp [Nat.mod_eq_of_lt hr]
        · simp [Nat.mul_add_div h2ℓ, Nat.div_eq_of_lt hr]
      right_inv := fun u ↦ Nat.div_add_mod u (2 * ℓ) }
  have hge : Summable fun p : Fin (2 * ℓ) × ℕ ↦ g (e p) := hg.comp_injective e.injective
  rw [← e.tsum_eq g, hge.tsum_prod' (fun t ↦ hge.comp_injective (Prod.mk_right_injective t)),
    tsum_fintype]
  rfl

private lemma lacunary_isNonResonantModZ {ℓ P C : ℕ} (hℓ : 1 ≤ ℓ) (hP : 2 ≤ P) (hC : 2 ≤ C)
    (base : Fin (2 * ℓ) → ℕ) (hbase_ge : ∀ t, 2 ≤ base t) (hbase_dvd : ∀ t, base t ∣ P) :
    IsNonResonantModZ
      (fun t : Fin (2 * ℓ) ↦ ∑' k : ℕ, ((base t : ℝ) ^ lacunaryExp ℓ P C (2 * ℓ * k + t.1))⁻¹) := by
  have hP_pos : 0 < P := by omega
  have hbase_le : ∀ t, base t ≤ P := fun t ↦ Nat.le_of_dvd hP_pos (hbase_dvd t)
  have hW_step : ∀ m, lacunaryExp ℓ P C m + 1 ≤ lacunaryExp ℓ P C (m + 1) := fun m ↦ by
    have := lacunaryExp_succ_sub_ge ℓ P C hP m; omega
  have hW_strict : StrictMono (lacunaryExp ℓ P C) := lacunaryExp_strictMono ℓ P C hP hC
  rw [isNonResonantModZ_iff]
  intro c hc m₀ hm₀
  have hex : ∃ t₀ : Fin (2 * ℓ), c t₀ ≠ 0 := by
    by_contra h; push Not at h; exact hc (funext h)
  rcases hex with ⟨t₀, ht₀⟩
  let B : ℕ := Finset.univ.sup fun t : Fin (2 * ℓ) ↦ (c t).natAbs
  have hB_ge : 1 ≤ B :=
    le_trans (Int.natAbs_pos.mpr ht₀)
      (Finset.le_sup (f := fun t : Fin (2 * ℓ) ↦ (c t).natAbs) (Finset.mem_univ t₀))
  have hB_le : ∀ t : Fin (2 * ℓ), |(c t : ℝ)| ≤ (B : ℝ) := fun t ↦ by
    have h1 : (c t).natAbs ≤ B :=
      Finset.le_sup (f := fun t : Fin (2 * ℓ) ↦ (c t).natAbs) (Finset.mem_univ t)
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h1
  let m : ℕ := 2 * ℓ * (4 * B + 1) + t₀.1
  have hm_pos : 1 ≤ m := by dsimp [m]; nlinarith
  have h4B_lt : (4 * B : ℝ) < (2 : ℝ) ^ m := by
    have hlt : 4 * B < m := by dsimp [m]; nlinarith
    exact_mod_cast lt_trans hlt (Nat.lt_two_pow_self (n := m))
  let D : ℕ := P ^ lacunaryExp ℓ P C (m - 1)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have h2ℓ_pos : 0 < 2 * ℓ := by omega
  let g : ℕ → ℝ := fun u ↦
    let t : Fin (2 * ℓ) := ⟨u % (2 * ℓ), Nat.mod_lt u h2ℓ_pos⟩
    (c t : ℝ) * ((base t : ℝ) ^ lacunaryExp ℓ P C u)⁻¹
  have hg_abs_le : ∀ u : ℕ, |g u| ≤ (B : ℝ) * ((2 : ℝ) ^ lacunaryExp ℓ P C u)⁻¹ := fun u ↦ by
    dsimp only [g]
    have hpow_nn : ∀ v, (0 : ℝ) ≤ (base v : ℝ) ^ lacunaryExp ℓ P C u := fun _ ↦ by positivity
    rw [abs_mul, abs_inv, abs_of_nonneg (hpow_nn _)]
    refine mul_le_mul (hB_le _) ?_ (by positivity) (by positivity)
    exact inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hbase_ge _) _)
  have hg_summable : Summable g := by
    have hdom : Summable fun u : ℕ ↦ (B : ℝ) * ((2 : ℝ) ^ lacunaryExp ℓ P C u)⁻¹ :=
      (lacunary_summable (le_refl 2) (lacunaryExp ℓ P C) hW_step id strictMono_id).mul_left (B : ℝ)
    exact Summable.of_norm_bounded hdom fun u ↦ by simpa [Real.norm_eq_abs] using hg_abs_le u
  have hsum_eq : ∑' u : ℕ, g u = (m₀ : ℝ) := by
    rw [← tsum_fin_two_mul_eq_tsum_nat hℓ g hg_summable, ← hm₀]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hcongr : ∀ k : ℕ, g (2 * ℓ * k + t.1) =
        (c t : ℝ) * ((base t : ℝ) ^ lacunaryExp ℓ P C (2 * ℓ * k + t.1))⁻¹ := fun k ↦ by
      have hfin : (⟨(2 * ℓ * k + t.1) % (2 * ℓ), Nat.mod_lt _ h2ℓ_pos⟩ : Fin (2 * ℓ)) = t :=
        Fin.ext (by dsimp only; rw [Nat.mul_add_mod (2 * ℓ) k t.1, Nat.mod_eq_of_lt t.2])
      dsimp only [g]; rw [hfin]
    simp_rw [hcongr]
    rw [tsum_mul_left]
  have hsplit1 := (hg_summable.sum_add_tsum_nat_add m).symm
  have hsplit2 := ((hg_summable.comp_injective (add_left_injective m)).sum_add_tsum_nat_add 1).symm
  simp only [Finset.sum_range_one] at hsplit2
  simp only [Function.comp_apply, zero_add] at hsplit2
  have htotal : (m₀ : ℝ) = (∑ u ∈ Finset.range m, g u) + g m + ∑' k : ℕ, g (m + 1 + k) := by
    rw [← hsum_eq, hsplit1, hsplit2]
    have hshift : (fun k : ℕ ↦ g (k + 1 + m)) = (fun k : ℕ ↦ g (m + 1 + k)) := by
      ext k; congr 1; omega
    rw [hshift]; ring
  have hhead_int : ∃ z : ℤ, (D : ℝ) * (∑ u ∈ Finset.range m, g u) = (z : ℝ) := by
    rw [Finset.mul_sum]
    suffices ∀ u ∈ Finset.range m, ∃ z : ℤ, (D : ℝ) * g u = (z : ℝ) by
      choose z hz using this
      refine ⟨∑ u ∈ (Finset.range m).attach, z u.1 u.2, ?_⟩
      rw [Int.cast_sum, ← Finset.sum_attach (Finset.range m)]
      exact Finset.sum_congr rfl fun u _ ↦ hz u.1 u.2
    intro u hu
    have hum : u ≤ m - 1 := by rw [Finset.mem_range] at hu; omega
    let t : Fin (2 * ℓ) := ⟨u % (2 * ℓ), Nat.mod_lt u h2ℓ_pos⟩
    obtain ⟨q, hq⟩ := dvd_trans (pow_dvd_pow_of_dvd (hbase_dvd t) _)
      (pow_dvd_pow P (hW_strict.monotone hum))
    refine ⟨c t * (q : ℤ), ?_⟩
    have hbase_ne : ((base t : ℝ) ^ lacunaryExp ℓ P C u) ≠ 0 := by have := hbase_ge t; positivity
    have hD_eq : (D : ℝ) = (base t : ℝ) ^ lacunaryExp ℓ P C u * (q : ℝ) := by
      dsimp [D]; exact_mod_cast hq
    dsimp only [g, t] at hbase_ne hD_eq ⊢; rw [hD_eq]; push_cast; field_simp [hbase_ne]
  rcases hhead_int with ⟨z_head, hz_head⟩
  let L : ℝ := (D : ℝ) * g m
  let T : ℝ := (D : ℝ) * ∑' k : ℕ, g (m + 1 + k)
  have hLT_int : L + T = (((D : ℤ) * m₀ - z_head : ℤ) : ℝ) := by
    have hmul : (D : ℝ) * (m₀ : ℝ) = (D : ℝ) * (∑ u ∈ Finset.range m, g u) + L + T := by
      rw [htotal]; dsimp [L, T]; ring
    rw [hz_head] at hmul; push_cast; linarith
  have hgm : g m = (c t₀ : ℝ) * ((base t₀ : ℝ) ^ lacunaryExp ℓ P C m)⁻¹ := by
    have hfin : (⟨m % (2 * ℓ), Nat.mod_lt m h2ℓ_pos⟩ : Fin (2 * ℓ)) = t₀ :=
      Fin.ext (by
        dsimp only [m]
        rw [Nat.mul_add_mod (2 * ℓ) (4 * B + 1) t₀.1, Nat.mod_eq_of_lt t₀.2])
    dsimp only [g]; rw [hfin]
  have hP_lt_two_pow : (P : ℝ) < (2 : ℝ) ^ P := by exact_mod_cast Nat.lt_two_pow_self (n := P)
  have hD_le : (D : ℝ) ≤ (2 : ℝ) ^ (P * lacunaryExp ℓ P C (m - 1)) := by
    dsimp [D]; rw [pow_mul, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg P) hP_lt_two_pow.le _
  have hWm_ge : P * lacunaryExp ℓ P C (m - 1) + m ≤ lacunaryExp ℓ P C m := by
    have h := lacunaryExp_succ_ge_P_mul_add ℓ P C hP hC (m - 1)
    rwa [Nat.sub_add_cancel hm_pos] at h
  have hL_upper : |L| < 1 / 4 := by
    have h1 : |L| ≤ (B : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
      dsimp [L]
      have hpow_nn : (0 : ℝ) ≤ (base t₀ : ℝ) ^ lacunaryExp ℓ P C m := by positivity
      rw [hgm, abs_mul, abs_of_pos hD_pos, abs_mul, abs_inv, abs_of_nonneg hpow_nn]
      calc
        (D : ℝ) * (|(c t₀ : ℝ)| * ((base t₀ : ℝ) ^ lacunaryExp ℓ P C m)⁻¹)
          ≤ (2 : ℝ) ^ (P * lacunaryExp ℓ P C (m - 1)) *
              ((B : ℝ) * ((2 : ℝ) ^ lacunaryExp ℓ P C m)⁻¹) := by
            refine mul_le_mul hD_le (mul_le_mul (hB_le t₀) ?_ (by positivity) (by positivity))
              (by positivity) (by positivity)
            exact inv_anti₀ (by positivity)
              (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hbase_ge t₀) _)
        _ ≤ (2 : ℝ) ^ (P * lacunaryExp ℓ P C (m - 1)) *
              ((B : ℝ) * ((2 : ℝ) ^ (P * lacunaryExp ℓ P C (m - 1) + m))⁻¹) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (by positivity)
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hWm_ge)
        _ = (B : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
            rw [pow_add, mul_inv]
            have hne : ((2 : ℝ) ^ (P * lacunaryExp ℓ P C (m - 1))) ≠ 0 := by positivity
            field_simp [hne]
    exact lt_of_le_of_lt h1 (by rw [mul_inv_lt_iff₀ (by positivity)]; linarith)
  have hL_lower : (D : ℝ) * ((2 : ℝ) ^ (P * lacunaryExp ℓ P C m))⁻¹ ≤ |L| := by
    have hc0 : (1 : ℝ) ≤ |(c t₀ : ℝ)| := by exact_mod_cast Int.one_le_abs ht₀
    have hbase_le_pow : (base t₀ : ℝ) ^ lacunaryExp ℓ P C m ≤
        (2 : ℝ) ^ (P * lacunaryExp ℓ P C m) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _)
        (le_trans (by exact_mod_cast hbase_le t₀) hP_lt_two_pow.le) _
    dsimp [L]
    have hpow_nn : (0 : ℝ) ≤ (base t₀ : ℝ) ^ lacunaryExp ℓ P C m := by positivity
    rw [hgm, abs_mul, abs_of_pos hD_pos, abs_mul, abs_inv, abs_of_nonneg hpow_nn]
    calc
      (D : ℝ) * ((2 : ℝ) ^ (P * lacunaryExp ℓ P C m))⁻¹
        = (D : ℝ) * (1 * ((2 : ℝ) ^ (P * lacunaryExp ℓ P C m))⁻¹) := by ring
      _ ≤ (D : ℝ) * (|(c t₀ : ℝ)| * ((base t₀ : ℝ) ^ lacunaryExp ℓ P C m)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hc0 (inv_anti₀ (by have := hbase_ge t₀; positivity) hbase_le_pow)
              (by positivity) (by positivity))
            hD_pos.le
  have hT_upper : |T| < |L| / 2 := by
    have htail_sum : Summable fun k : ℕ ↦ g (m + 1 + k) :=
      hg_summable.comp_injective (add_right_injective (m + 1))
    have htail_dom : Summable fun k : ℕ ↦ (B : ℝ) * ((2 : ℝ) ^ lacunaryExp ℓ P C (m + 1 + k))⁻¹ :=
      (lacunary_summable (le_refl 2) (lacunaryExp ℓ P C) hW_step (fun k ↦ m + 1 + k)
        (strictMono_id.const_add (m + 1))).mul_left (B : ℝ)
    have htsum_abs : |∑' k : ℕ, g (m + 1 + k)| ≤
        2 * (B : ℝ) * ((2 : ℝ) ^ lacunaryExp ℓ P C (m + 1))⁻¹ := by
      calc
        |∑' k : ℕ, g (m + 1 + k)| ≤ ∑' k : ℕ, |g (m + 1 + k)| := by
            simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm htail_sum.norm
        _ ≤ ∑' k : ℕ, (B : ℝ) * ((2 : ℝ) ^ lacunaryExp ℓ P C (m + 1 + k))⁻¹ :=
            htail_sum.norm.tsum_le_tsum (fun k ↦ hg_abs_le (m + 1 + k)) htail_dom
        _ = (B : ℝ) * ∑' k : ℕ, ((2 : ℝ) ^ lacunaryExp ℓ P C (m + 1 + k))⁻¹ := tsum_mul_left
        _ ≤ (B : ℝ) * (2 * ((2 : ℝ) ^ lacunaryExp ℓ P C (m + 1))⁻¹) := by
            gcongr; exact tsum_inv_pow_lacunary_le (le_refl 2) (lacunaryExp ℓ P C) hW_step (m + 1)
        _ = 2 * (B : ℝ) * ((2 : ℝ) ^ lacunaryExp ℓ P C (m + 1))⁻¹ := by ring
    have hT_le : |T| ≤
        (D : ℝ) * (2 * (B : ℝ) * ((2 : ℝ) ^ (P * lacunaryExp ℓ P C m + (m + 1)))⁻¹) := by
      dsimp [T]; rw [abs_mul, abs_of_pos hD_pos]
      refine mul_le_mul_of_nonneg_left (le_trans htsum_abs ?_) hD_pos.le
      gcongr
      · norm_num
      · exact lacunaryExp_succ_ge_P_mul_add ℓ P C hP hC m
    have hT_lt : (D : ℝ) * (2 * (B : ℝ) * ((2 : ℝ) ^ (P * lacunaryExp ℓ P C m + (m + 1)))⁻¹) <
        ((D : ℝ) * ((2 : ℝ) ^ (P * lacunaryExp ℓ P C m))⁻¹) / 2 := by
      rw [pow_add, pow_succ, mul_inv, mul_inv]
      have hpos1 : (0 : ℝ) < (D : ℝ) * ((2 : ℝ) ^ (P * lacunaryExp ℓ P C m))⁻¹ := by positivity
      have hcoeff : 2 * (B : ℝ) * (((2 : ℝ) ^ m)⁻¹ * (2 : ℝ)⁻¹) < 1 / 2 := by
        have : (B : ℝ) * ((2 : ℝ) ^ m)⁻¹ < 1 / 4 := by
          rw [mul_inv_lt_iff₀ (by positivity)]; linarith
        linarith
      nlinarith
    exact lt_of_le_of_lt hT_le (lt_of_lt_of_le hT_lt (by linarith))
  have hL_pos : 0 < |L| := lt_of_lt_of_le (by positivity) hL_lower
  have hLT_pos : 0 < |L + T| := by
    have := abs_add_le (L + T) (-T)
    simp only [add_neg_cancel_right, abs_neg] at this
    linarith
  have hLT_lt_one : |L + T| < 1 := by linarith [abs_add_le L T]
  have hint_abs : (1 : ℝ) ≤ |(((D : ℤ) * m₀ - z_head : ℤ) : ℝ)| := by
    have hne : ((D : ℤ) * m₀ - z_head : ℤ) ≠ 0 := by
      intro h0; rw [h0, Int.cast_zero] at hLT_int; rw [hLT_int, abs_zero] at hLT_pos
      exact lt_irrefl 0 hLT_pos
    exact_mod_cast Int.one_le_abs hne
  rw [hLT_int] at hLT_lt_one
  linarith

private lemma lacunary_eventually_fract_le {ℓ C : ℕ} (hℓ : 1 ≤ ℓ) (p : Fin ℓ → ℕ+)
    (hp : ∀ i : Fin ℓ, 2 ≤ (p i : ℕ)) (hC : 2 ≤ C) {δ' : ℝ}
    (hδ'_half : δ' ≤ 1 / 2) (hC_bound : 2 * ((2 : ℝ) ^ C)⁻¹ ≤ δ') :
    let P : ℕ := ∏ i : Fin ℓ, (p i : ℕ)
    let y : Fin (2 * ℓ) → ℝ := fun t ↦
      ∑' k : ℕ, (((p ⟨t.1 / 2, by omega⟩ : ℕ) : ℝ) ^ lacunaryExp ℓ P C (2 * ℓ * k + t.1))⁻¹
    {n : Fin ℓ → ℕ+ |
      ∀ j : Fin (2 * ℓ),
        δ' < Int.fract (((∏ i : Fin ℓ, (p i : ℕ) ^ (n i : ℕ) : ℕ) : ℝ) * y j)}.Finite := by
  intro P y
  have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦ by have := hp i; omega
  have hP_ge : 2 ≤ P := by
    let i0 : Fin ℓ := ⟨0, by omega⟩
    exact le_trans (hp i0) (Nat.le_of_dvd hP_pos (Finset.dvd_prod_of_mem _ (Finset.mem_univ i0)))
  have hW_step : ∀ m, lacunaryExp ℓ P C m + 1 ≤ lacunaryExp ℓ P C (m + 1) := fun m ↦ by
    have := lacunaryExp_succ_sub_ge ℓ P C hP_ge m; omega
  have hW_strict : StrictMono (lacunaryExp ℓ P C) := lacunaryExp_strictMono ℓ P C hP_ge hC
  have hy_summable : ∀ t : Fin (2 * ℓ),
      Summable fun k : ℕ ↦
        (((p ⟨t.1 / 2, by omega⟩ : ℕ) : ℝ) ^ lacunaryExp ℓ P C (2 * ℓ * k + t.1))⁻¹ := fun t ↦
    lacunary_summable (hp ⟨t.1 / 2, by omega⟩) (lacunaryExp ℓ P C) hW_step
      (fun k ↦ 2 * ℓ * k + t.1) (fun a b hab ↦ by nlinarith)
  let M : ℕ := ℓ * lacunaryExp ℓ P C (2 * ℓ) * P
  let Box : Set (Fin ℓ → ℕ+) := {n : Fin ℓ → ℕ+ | ∀ i : Fin ℓ, (n i : ℕ) ≤ M}
  have hBox_finite : Box.Finite := by
    let f : (Fin ℓ → Fin (M + 1)) → (Fin ℓ → ℕ+) := fun g i ↦ ⟨max 1 (g i).1, by omega⟩
    refine (Set.finite_range f).subset fun n hn ↦ ?_
    refine ⟨fun i ↦ ⟨(n i : ℕ), Nat.lt_succ_of_le (hn i)⟩, ?_⟩
    ext i; exact Subtype.ext (Nat.max_eq_right (n i).pos)
  refine hBox_finite.subset fun n hn ↦ ?_
  by_contra hnot
  simp only [Box, Set.mem_ofPred_eq, not_forall, not_le] at hnot
  rcases hnot with ⟨i_big, hi_big⟩
  have : Nonempty (Fin ℓ) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin ℓ ↦ ((n i : ℕ) : ℝ) * Real.log (p i : ℕ)) Finset.univ_nonempty
  have hlog_pos : ∀ i : Fin ℓ, 0 < Real.log (p i : ℕ) := fun i ↦
    Real.log_pos (by exact_mod_cast (show 1 < (p i : ℕ) by have := hp i; omega))
  have hlog_P_le : Real.log (P : ℝ) ≤ (P : ℝ) * Real.log (p i_big : ℕ) := by
    have hP_le_pow : (P : ℝ) ≤ ((p i_big : ℕ) : ℝ) ^ P :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := P)).le)
        (pow_le_pow_left₀ (a := (2 : ℝ)) (b := ((p i_big : ℕ) : ℝ))
          (by norm_num) (by exact_mod_cast hp i_big) _)
    calc
      Real.log (P : ℝ) ≤ Real.log (((p i_big : ℕ) : ℝ) ^ P) :=
        Real.log_le_log (by positivity) hP_le_pow
      _ = (P : ℝ) * Real.log (p i_big : ℕ) := by rw [Real.log_pow]
  have hni₀_ge : lacunaryExp ℓ P C (2 * i₀.1) ≤ (n i₀ : ℕ) := by
    have hlog_cmp : (lacunaryExp ℓ P C (2 * ℓ) : ℝ) * Real.log (P : ℝ) ≤
        ((n i₀ : ℕ) : ℝ) * Real.log (p i₀ : ℕ) := by
      have h1 : (lacunaryExp ℓ P C (2 * ℓ) : ℝ) * Real.log (P : ℝ) ≤
          (M : ℝ) * Real.log (p i_big : ℕ) := by
        have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
        have hM_eq : (M : ℝ) = (ℓ : ℝ) * (lacunaryExp ℓ P C (2 * ℓ) : ℝ) * (P : ℝ) := by
          dsimp [M]; push_cast; ring
        rw [hM_eq]
        have hW_nn : (0 : ℝ) ≤ (lacunaryExp ℓ P C (2 * ℓ) : ℝ) := Nat.cast_nonneg _
        have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg _
        have hlog_nn : 0 ≤ Real.log (p i_big : ℕ) := (hlog_pos i_big).le
        have hstep1 : (lacunaryExp ℓ P C (2 * ℓ) : ℝ) * Real.log (P : ℝ) ≤
            (lacunaryExp ℓ P C (2 * ℓ) : ℝ) * ((P : ℝ) * Real.log (p i_big : ℕ)) :=
          mul_le_mul_of_nonneg_left hlog_P_le hW_nn
        have hstep2 : 1 * ((lacunaryExp ℓ P C (2 * ℓ) : ℝ) * (P : ℝ) * Real.log (p i_big : ℕ)) ≤
            (ℓ : ℝ) * ((lacunaryExp ℓ P C (2 * ℓ) : ℝ) * (P : ℝ) * Real.log (p i_big : ℕ)) :=
          mul_le_mul_of_nonneg_right hℓ_ge1 (mul_nonneg (mul_nonneg hW_nn hP_nn) hlog_nn)
        linarith
      have h2 : (M : ℝ) * Real.log (p i_big : ℕ) ≤
          ((n i_big : ℕ) : ℝ) * Real.log (p i_big : ℕ) := by
        gcongr
      exact le_trans (le_trans h1 h2) (hi₀_max i_big (Finset.mem_univ _))
    have hpi₀_le_P : Real.log (p i₀ : ℕ) ≤ Real.log (P : ℝ) :=
      Real.log_le_log (by have := hp i₀; positivity)
        (by exact_mod_cast Nat.le_of_dvd hP_pos (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀)))
    have hW_le : (lacunaryExp ℓ P C (2 * i₀.1) : ℝ) ≤ (lacunaryExp ℓ P C (2 * ℓ) : ℝ) := by
      exact_mod_cast hW_strict.monotone (show 2 * i₀.1 ≤ 2 * ℓ by omega)
    have hmul_le : (lacunaryExp ℓ P C (2 * i₀.1) : ℝ) * Real.log (p i₀ : ℕ) ≤
        ((n i₀ : ℕ) : ℝ) * Real.log (p i₀ : ℕ) :=
      le_trans (mul_le_mul hW_le hpi₀_le_P (hlog_pos i₀).le (Nat.cast_nonneg _)) hlog_cmp
    exact_mod_cast le_of_mul_le_mul_right hmul_le (hlog_pos i₀)
  let s : ℕ := ∏ i : Fin ℓ, (p i : ℕ) ^ (n i : ℕ)
  have hs_le : (s : ℝ) ≤ ((p i₀ : ℕ) : ℝ) ^ (ℓ * (n i₀ : ℕ)) := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by
      exact_mod_cast Finset.prod_pos fun i _ ↦ pow_pos (by have := hp i; omega) (n i : ℕ)
    rw [← Real.log_le_log_iff hs_pos (by have := hp i₀; positivity)]
    dsimp [s]
    rw [Nat.cast_prod, Real.log_prod fun i _ ↦ by have := hp i; positivity, Real.log_pow]
    calc
      ∑ i : Fin ℓ, Real.log (((p i : ℕ) ^ (n i : ℕ) : ℕ) : ℝ)
        = ∑ i : Fin ℓ, ((n i : ℕ) : ℝ) * Real.log (p i : ℕ) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_pow, Real.log_pow]
      _ ≤ ∑ _i : Fin ℓ, ((n i₀ : ℕ) : ℝ) * Real.log (p i₀ : ℕ) :=
            Finset.sum_le_sum fun i _ ↦ hi₀_max i (Finset.mem_univ i)
      _ = ((ℓ * (n i₀ : ℕ) : ℕ) : ℝ) * Real.log (p i₀ : ℕ) := by
            simp [Finset.sum_const]; ring
  let idx : ℕ → ℕ := fun r ↦ 2 * ℓ * (r / 2) + 2 * i₀.1 + r % 2
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun r ↦ by
    have hdiv : 2 * (r / 2) + r % 2 = r := Nat.div_add_mod r 2
    have hmod : r % 2 < 2 := Nat.mod_lt r (by decide)
    dsimp [idx]
    rcases Nat.eq_zero_or_pos (r % 2) with h0 | h1
    · have hq : (r + 1) / 2 = r / 2 := by omega
      have hr : (r + 1) % 2 = 1 := by omega
      rw [h0, hq, hr]; omega
    · have h0 : r % 2 = 1 := by omega
      have hq : (r + 1) / 2 = r / 2 + 1 := by omega
      have hr : (r + 1) % 2 = 0 := by omega
      rw [h0, hq, hr]; nlinarith
  let A : ℕ → ℕ := fun r ↦ lacunaryExp ℓ P C (idx r)
  have hA_strict : StrictMono A := hW_strict.comp hidx_strict
  have hA0 : A 0 ≤ (n i₀ : ℕ) := by simpa [A, idx] using hni₀_ge
  have hex_gt : ∃ r : ℕ, (n i₀ : ℕ) < A r := ⟨(n i₀ : ℕ) + 1,
    lt_of_lt_of_le (Nat.lt_succ_self _) (hA_strict.id_le _)⟩
  let r_next : ℕ := Nat.find hex_gt
  have hr_next_gt : (n i₀ : ℕ) < A r_next := Nat.find_spec hex_gt
  have hr_next_pos : 1 ≤ r_next := by
    rcases Nat.eq_zero_or_pos r_next with h0 | hpos
    · rw [h0] at hr_next_gt; omega
    · exact hpos
  let r : ℕ := r_next - 1
  have hAr_le : A r ≤ (n i₀ : ℕ) := by
    have hnot_lt : ¬ (n i₀ : ℕ) < A r := Nat.find_min hex_gt (by omega)
    omega
  have hAr_lt : (n i₀ : ℕ) < A (r + 1) := by rwa [Nat.sub_add_cancel hr_next_pos]
  let b : ℕ := r % 2
  let k₀ : ℕ := r / 2
  let t : Fin (2 * ℓ) := ⟨2 * i₀.1 + b, by omega⟩
  have hpi₀_eq : (⟨t.1 / 2, by omega⟩ : Fin ℓ) = i₀ := Fin.ext (by dsimp [t, b]; omega)
  have hsplit := ((hy_summable t).sum_add_tsum_nat_add (k₀ + 1)).symm
  have hs_yt : (s : ℝ) * y t =
      (s : ℝ) * (∑ k ∈ Finset.range (k₀ + 1),
        (((p i₀ : ℕ) : ℝ) ^ lacunaryExp ℓ P C (2 * ℓ * k + t.1))⁻¹) +
      (s : ℝ) * (∑' k : ℕ,
        (((p i₀ : ℕ) : ℝ) ^ lacunaryExp ℓ P C (2 * ℓ * (k + (k₀ + 1)) + t.1))⁻¹) := by
    dsimp only [y]; rw [hsplit, mul_add, hpi₀_eq]
  have hhead_int : ∃ z : ℤ,
      (s : ℝ) * (∑ k ∈ Finset.range (k₀ + 1),
        (((p i₀ : ℕ) : ℝ) ^ lacunaryExp ℓ P C (2 * ℓ * k + t.1))⁻¹) = (z : ℝ) := by
    rw [Finset.mul_sum]
    suffices ∀ k ∈ Finset.range (k₀ + 1),
        ∃ z : ℤ, (s : ℝ) * (((p i₀ : ℕ) : ℝ) ^ lacunaryExp ℓ P C (2 * ℓ * k + t.1))⁻¹ = (z : ℝ) by
      choose z hz using this
      refine ⟨∑ k ∈ (Finset.range (k₀ + 1)).attach, z k.1 k.2, ?_⟩
      rw [Int.cast_sum, ← Finset.sum_attach (Finset.range (k₀ + 1))]
      exact Finset.sum_congr rfl fun k _ ↦ hz k.1 k.2
    intro k hk
    have hk_le : k ≤ k₀ := by rw [Finset.mem_range] at hk; omega
    have hidx_le : 2 * ℓ * k + t.1 ≤ idx r := by
      dsimp [t, b, k₀, idx] at hk_le ⊢; nlinarith
    have hW_le_n : lacunaryExp ℓ P C (2 * ℓ * k + t.1) ≤ (n i₀ : ℕ) :=
      le_trans (hW_strict.monotone hidx_le) hAr_le
    obtain ⟨q, hq⟩ := dvd_trans (pow_dvd_pow _ hW_le_n)
      (Finset.dvd_prod_of_mem (fun i : Fin ℓ ↦ (p i : ℕ) ^ (n i : ℕ)) (Finset.mem_univ i₀))
    refine ⟨(q : ℤ), ?_⟩
    have hne : ((p i₀ : ℕ) : ℝ) ^ lacunaryExp ℓ P C (2 * ℓ * k + t.1) ≠ 0 := by
      have := hp i₀; positivity
    have hs_eq : (s : ℝ) = ((p i₀ : ℕ) : ℝ) ^ lacunaryExp ℓ P C (2 * ℓ * k + t.1) * (q : ℝ) := by
      dsimp [s]; exact_mod_cast hq
    rw [hs_eq]; push_cast; field_simp [hne]
  rcases hhead_int with ⟨z_int, hz_int⟩
  let T : ℝ := (s : ℝ) * ∑' k : ℕ,
    (((p i₀ : ℕ) : ℝ) ^ lacunaryExp ℓ P C (2 * ℓ * (k + (k₀ + 1)) + t.1))⁻¹
  have hT_nonneg : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ ↦ by positivity)
  let m₁ : ℕ := 2 * ℓ * (k₀ + 1) + t.1
  have hW_first : ℓ * A (r + 1) + C ≤ lacunaryExp ℓ P C m₁ := by
    refine le_trans (lacunaryExp_ge_mul_add ℓ P C hP_ge (idx (r + 1))) (hW_strict.monotone ?_)
    have hdiv : 2 * (r / 2) + r % 2 = r := Nat.div_add_mod r 2
    have hmod : r % 2 < 2 := Nat.mod_lt r (by decide)
    dsimp [m₁, idx, k₀, t, b]
    rcases Nat.eq_zero_or_pos (r % 2) with h0 | h1
    · have hq : (r + 1) / 2 = r / 2 := by omega
      have hr : (r + 1) % 2 = 1 := by omega
      rw [h0, hq, hr]; nlinarith
    · have h0 : r % 2 = 1 := by omega
      have hq : (r + 1) / 2 = r / 2 + 1 := by omega
      have hr : (r + 1) % 2 = 0 := by omega
      rw [h0, hq, hr]; nlinarith
  have hT_le_δ' : T ≤ δ' := by
    have hsum_tail : Summable fun k : ℕ ↦
        (((p i₀ : ℕ) : ℝ) ^ lacunaryExp ℓ P C (2 * ℓ * (k + (k₀ + 1)) + t.1))⁻¹ := by
      have h := (hy_summable t).comp_injective (add_left_injective (k₀ + 1))
      simp only [hpi₀_eq] at h
      exact h
    have hsum_m₁ : Summable fun k : ℕ ↦ (((p i₀ : ℕ) : ℝ) ^ lacunaryExp ℓ P C (m₁ + k))⁻¹ :=
      lacunary_summable (hp i₀) (lacunaryExp ℓ P C) hW_step (fun k ↦ m₁ + k)
        (strictMono_id.const_add m₁)
    have htail_le : ∑' k : ℕ,
        (((p i₀ : ℕ) : ℝ) ^ lacunaryExp ℓ P C (2 * ℓ * (k + (k₀ + 1)) + t.1))⁻¹ ≤
        2 * (((p i₀ : ℕ) : ℝ) ^ lacunaryExp ℓ P C m₁)⁻¹ := by
      refine le_trans (hsum_tail.tsum_le_tsum (fun k ↦ ?_) hsum_m₁)
        (tsum_inv_pow_lacunary_le (hp i₀) (lacunaryExp ℓ P C) hW_step m₁)
      refine inv_anti₀ (by have := hp i₀; positivity) ?_
      exact pow_le_pow_right₀ (by have := hp i₀; exact_mod_cast (by omega : 1 ≤ (p i₀ : ℕ)))
        (hW_strict.monotone (by dsimp [m₁]; nlinarith))
    have hs_le' : (s : ℝ) ≤ ((p i₀ : ℕ) : ℝ) ^ (ℓ * A (r + 1)) :=
      le_trans hs_le (pow_le_pow_right₀
        (by have := hp i₀; exact_mod_cast (by omega : 1 ≤ (p i₀ : ℕ)))
        (Nat.mul_le_mul_left ℓ hAr_lt.le))
    have hpow_le : ((p i₀ : ℕ) : ℝ) ^ (ℓ * A (r + 1)) *
        (((p i₀ : ℕ) : ℝ) ^ lacunaryExp ℓ P C m₁)⁻¹ ≤ ((2 : ℝ) ^ C)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by have := hp i₀; positivity)]
      have h1 : ((p i₀ : ℕ) : ℝ) ^ (ℓ * A (r + 1)) * (2 : ℝ) ^ C ≤
          ((p i₀ : ℕ) : ℝ) ^ (ℓ * A (r + 1) + C) := by
        rw [pow_add]; gcongr; exact_mod_cast hp i₀
      have h2 : ((p i₀ : ℕ) : ℝ) ^ (ℓ * A (r + 1) + C) ≤
          ((p i₀ : ℕ) : ℝ) ^ lacunaryExp ℓ P C m₁ :=
        pow_le_pow_right₀ (by have := hp i₀; exact_mod_cast (by omega : 1 ≤ (p i₀ : ℕ))) hW_first
      have h3 : ((2 : ℝ) ^ C)⁻¹ * ((p i₀ : ℕ) : ℝ) ^ lacunaryExp ℓ P C m₁ * (2 : ℝ) ^ C =
          ((p i₀ : ℕ) : ℝ) ^ lacunaryExp ℓ P C m₁ := by
        have hne : ((2 : ℝ) ^ C) ≠ 0 := by positivity
        field_simp [hne]
      exact le_of_mul_le_mul_right (by rw [h3]; exact le_trans h1 h2) (by positivity)
    calc
      T ≤ ((p i₀ : ℕ) : ℝ) ^ (ℓ * A (r + 1)) *
            (2 * (((p i₀ : ℕ) : ℝ) ^ lacunaryExp ℓ P C m₁)⁻¹) :=
          mul_le_mul hs_le' htail_le (tsum_nonneg fun _ ↦ by positivity) (by positivity)
      _ = 2 * (((p i₀ : ℕ) : ℝ) ^ (ℓ * A (r + 1)) *
            (((p i₀ : ℕ) : ℝ) ^ lacunaryExp ℓ P C m₁)⁻¹) := by ring
      _ ≤ 2 * ((2 : ℝ) ^ C)⁻¹ := by gcongr
      _ ≤ δ' := hC_bound
  have hT_lt_one : T < 1 := lt_of_le_of_lt hT_le_δ' (lt_of_le_of_lt hδ'_half (by norm_num))
  have hfract : Int.fract ((s : ℝ) * y t) = T := by
    rw [hs_yt, hz_int, add_comm, Int.fract_add_intCast,
      Int.fract_eq_self.mpr ⟨hT_nonneg, hT_lt_one⟩]
  have hgt : δ' < Int.fract ((s : ℝ) * y t) := hn t
  rw [hfract] at hgt
  linarith

/-- Elementary proof under standard Lean axioms of Maucourant's Diophantine lemma: for any
`ℓ ≥ 1`, positive bases `p : Fin ℓ → ℕ+` with `2 ≤ p i`, and `δ > 0`, there exists
`y : Fin (2 * ℓ) → ℝ` which is non-resonant modulo `ℤ^{2ℓ}` (equivalently `1, y 0, ..., y (2ℓ - 1)`
are `ℚ`-linearly independent) such that all but finitely many `n : Fin ℓ → ℕ+` have some coordinate
`j` with `Int.fract ((∏ i, (p i) ^ (n i)) * y j) ≤ δ`. -/
theorem exists_isNonResonantModZ_eventually_fract_mul_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (p : Fin ℓ → ℕ+) (hp : ∀ i : Fin ℓ, 2 ≤ (p i : ℕ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : Fin (2 * ℓ) → ℝ,
      IsNonResonantModZ y ∧
      {n : Fin ℓ → ℕ+ |
        ∀ j : Fin (2 * ℓ),
          δ < Int.fract (((∏ i : Fin ℓ, (p i : ℕ) ^ (n i : ℕ) : ℕ) : ℝ) * y j)}.Finite := by
  let P : ℕ := ∏ i : Fin ℓ, (p i : ℕ)
  have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦ by have := hp i; omega
  have hP_ge : 2 ≤ P := by
    let i0 : Fin ℓ := ⟨0, by omega⟩
    exact le_trans (hp i0) (Nat.le_of_dvd hP_pos (Finset.dvd_prod_of_mem _ (Finset.mem_univ i0)))
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  obtain ⟨C₀, hC₀⟩ := exists_pow_lt_of_lt_one (show 0 < δ' / 2 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  let C : ℕ := max 2 C₀
  have hC_ge : 2 ≤ C := le_max_left _ _
  have hC_bound : 2 * ((2 : ℝ) ^ C)⁻¹ ≤ δ' := by
    have h1 : (1 / 2 : ℝ) ^ C ≤ (1 / 2 : ℝ) ^ C₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right 2 C₀)
    rw [show ((2 : ℝ) ^ C)⁻¹ = (1 / 2 : ℝ) ^ C by rw [one_div, inv_pow]]
    linarith
  let base : Fin (2 * ℓ) → ℕ := fun t ↦ (p ⟨t.1 / 2, by omega⟩ : ℕ)
  let y : Fin (2 * ℓ) → ℝ := fun t ↦
    ∑' k : ℕ, ((base t : ℝ) ^ lacunaryExp ℓ P C (2 * ℓ * k + t.1))⁻¹
  refine ⟨y, lacunary_isNonResonantModZ hℓ hP_ge hC_ge base
    (fun t ↦ hp ⟨t.1 / 2, by omega⟩)
    (fun t ↦ Finset.dvd_prod_of_mem (fun i : Fin ℓ ↦ (p i : ℕ))
      (Finset.mem_univ (⟨t.1 / 2, by omega⟩ : Fin ℓ))), ?_⟩
  have hfin := lacunary_eventually_fract_le hℓ p hp hC_ge (min_le_right δ (1 / 2)) hC_bound
  exact hfin.subset fun n hn j ↦ lt_of_le_of_lt (min_le_left δ (1 / 2)) (hn j)

end MaucourantConstruction

section NonBohrRecurrence

private lemma isNonResonantModZ_add_rat {d : ℕ} {y : Fin d → ℝ}
    (hy : IsNonResonantModZ y) (q : ℕ) (hq : 0 < q) :
    IsNonResonantModZ (fun j ↦ y j + (q : ℝ)⁻¹) := by
  rw [isNonResonantModZ_iff] at hy ⊢
  intro c hc m hm
  have hqc : (fun j ↦ (q : ℤ) * c j) ≠ 0 := by
    intro h0; apply hc; ext j
    exact (mul_eq_zero.mp (congr_fun h0 j)).resolve_left (by omega)
  let s : ℤ := ∑ j : Fin d, c j
  have hsum : ∑ j : Fin d, (((q : ℤ) * c j : ℤ) : ℝ) * y j = (((q : ℤ) * m - s : ℤ) : ℝ) := by
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have h1 : (q : ℝ) * ∑ j : Fin d, (c j : ℝ) * (y j + (q : ℝ)⁻¹) = (q : ℝ) * (m : ℝ) := by
      rw [hm]
    have h2 : (q : ℝ) * ∑ j : Fin d, (c j : ℝ) * (y j + (q : ℝ)⁻¹) =
        (∑ j : Fin d, (((q : ℤ) * c j : ℤ) : ℝ) * y j) + (s : ℝ) := by
      rw [Finset.mul_sum]
      have hterm : ∀ j : Fin d, (q : ℝ) * ((c j : ℝ) * (y j + (q : ℝ)⁻¹)) =
          (((q : ℤ) * c j : ℤ) : ℝ) * y j + (c j : ℝ) := fun j ↦ by
        push_cast; field_simp [hq_ne]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      dsimp [s]; push_cast; rfl
    have h3 : (∑ j : Fin d, (((q : ℤ) * c j : ℤ) : ℝ) * y j) = (q : ℝ) * (m : ℝ) - (s : ℝ) := by
      linarith
    rw [h3]; push_cast; rfl
  exact hy (fun j ↦ (q : ℤ) * c j) hqc ((q : ℤ) * m - s) hsum

private lemma distInt_ge_of_fract_mem_Icc {t a b : ℝ} (ha : a ≤ Int.fract t)
    (hb : Int.fract t ≤ b) : min a (1 - b) ≤ Real.distInt t := by
  rw [← Real.distInt_fract, Real.distInt_def, abs_sub_round_eq_min, Int.fract_fract]
  exact min_le_min ha (by linarith)

private lemma fract_nat_div_mem_Icc {s q : ℕ} (hq : 2 ≤ q) (hndvd : ¬ q ∣ s) :
    (q : ℝ)⁻¹ ≤ Int.fract ((s : ℝ) * (q : ℝ)⁻¹) ∧
      Int.fract ((s : ℝ) * (q : ℝ)⁻¹) ≤ 1 - (q : ℝ)⁻¹ := by
  have hq_pos : 0 < q := by omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hr_pos : 1 ≤ s % q := by
    have : s % q ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hr_lt : s % q < q := Nat.mod_lt s hq_pos
  have hdiv : (s : ℝ) * (q : ℝ)⁻¹ = ((s / q : ℕ) : ℝ) + ((s % q : ℕ) : ℝ) * (q : ℝ)⁻¹ := by
    have hR : (s : ℝ) = (q : ℝ) * ((s / q : ℕ) : ℝ) + ((s % q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod s q).symm
    rw [hR, add_mul, mul_comm (q : ℝ), mul_assoc, mul_inv_cancel₀ hqR_pos.ne', mul_one]
  have hmem0 : 0 ≤ ((s % q : ℕ) : ℝ) * (q : ℝ)⁻¹ := by positivity
  have hmem1 : ((s % q : ℕ) : ℝ) * (q : ℝ)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hqR_pos]; exact_mod_cast hr_lt
  have hfract : Int.fract ((s : ℝ) * (q : ℝ)⁻¹) = ((s % q : ℕ) : ℝ) * (q : ℝ)⁻¹ := by
    rw [hdiv, add_comm, ← Int.cast_natCast (s / q), Int.fract_add_intCast,
      Int.fract_eq_self.mpr ⟨hmem0, hmem1⟩]
  rw [hfract]
  constructor
  · have : (1 : ℝ) ≤ ((s % q : ℕ) : ℝ) := by exact_mod_cast hr_pos
    nlinarith [inv_pos.mpr hqR_pos]
  · have hle : ((s % q : ℕ) : ℝ) ≤ (q : ℝ) - 1 := by
      have hR : ((s % q : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show s % q + 1 ≤ q by omega)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hqR_pos.le)
    have hrhs : ((q : ℝ) - 1) * (q : ℝ)⁻¹ = 1 - (q : ℝ)⁻¹ := by field_simp [hqR_pos.ne']
    linarith

private lemma distInt_add_fract_le_ge {u v q : ℝ} (hq : 0 < q) (hu1 : q⁻¹ ≤ Int.fract u)
    (hu2 : Int.fract u ≤ 1 - q⁻¹) (hv : Int.fract v ≤ (2 * q)⁻¹) :
    (2 * q)⁻¹ ≤ Real.distInt (u + v) := by
  have hu_nn : 0 ≤ Int.fract u := Int.fract_nonneg u
  have hv_nn : 0 ≤ Int.fract v := Int.fract_nonneg v
  have hsum_nn : 0 ≤ Int.fract u + Int.fract v := by linarith
  have hsum_lt1 : Int.fract u + Int.fract v < 1 := by
    have : (2 * q)⁻¹ < q⁻¹ := by rw [inv_lt_inv₀ (by positivity) hq]; linarith
    linarith
  have hfract_sum : Int.fract (u + v) = Int.fract u + Int.fract v := by
    have h1 : u + v = (Int.fract u + Int.fract v) + ((⌊u⌋ + ⌊v⌋ : ℤ) : ℝ) := by
      simp only [Int.fract, Int.cast_add]; ring
    rw [h1, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hsum_nn, hsum_lt1⟩]
  have hdist := distInt_ge_of_fract_mem_Icc (t := u + v) (a := q⁻¹) (b := 1 - (2 * q)⁻¹)
    (by rw [hfract_sum]; linarith)
    (by rw [hfract_sum]
        have : 1 - q⁻¹ + (2 * q)⁻¹ = 1 - (2 * q)⁻¹ := by field_simp [hq.ne']; ring
        linarith)
  have hmin : (2 * q)⁻¹ ≤ min q⁻¹ (1 - (1 - (2 * q)⁻¹)) :=
    le_min (inv_anti₀ hq (by linarith)) (by linarith)
  exact le_trans hmin hdist

private lemma prime_dvd_finset_prod {ι : Type*} {q : ℕ} (hq : Nat.Prime q)
    (S : Finset ι) (f : ι → ℕ) (hdvd : q ∣ ∏ i ∈ S, f i) :
    ∃ i ∈ S, q ∣ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hdvd; exact absurd hdvd hq.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hidvd⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hidvd⟩

private lemma exists_pos_dist_torusMk_lower_of_finite_exc {α : Type*} {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d → ℝ) (hx : IsNonResonantModZ x) (s : α → ℕ) (hs : ∀ a, 0 < s a)
    {c : ℝ} (hc : 0 < c)
    (hfin : {a : α | dist (torusMk fun j ↦ (s a : ℝ) * x j) 0 < c}.Finite) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : α, ε ≤ dist (torusMk fun j ↦ (s a : ℝ) * x j) 0 := by
  classical
  have hpos_all : ∀ a : α, 0 < dist (torusMk fun j ↦ (s a : ℝ) * x j) 0 := by
    intro a
    refine lt_of_le_of_ne dist_nonneg fun h0 ↦ ?_
    obtain ⟨z, hz⟩ := torusMk_eq_zero_iff.mp (dist_eq_zero.mp h0.symm)
    let j0 : Fin d := ⟨0, by omega⟩
    let γ : Fin d → ℤ := fun j ↦ if j = j0 then (s a : ℤ) else 0
    have hγ : γ ≠ 0 := fun h ↦ by
      have := congr_fun h j0
      simp only [γ, ↓reduceIte, Pi.zero_apply] at this
      have := hs a; omega
    have hsum : ∑ j : Fin d, (γ j : ℝ) * x j = (z j0 : ℝ) := by
      rw [Finset.sum_eq_single j0]
      · simp only [γ, ↓reduceIte, Int.cast_natCast]; exact congr_fun hz j0
      · intro j _ hj; simp [γ, hj]
      · simp
    exact hx γ hγ (z j0) hsum
  let F : Finset α := hfin.toFinset
  by_cases hF : F.Nonempty
  · obtain ⟨a₀, _, hmin⟩ := F.exists_min_image
      (fun a ↦ dist (torusMk fun j ↦ (s a : ℝ) * x j) 0) hF
    refine ⟨min c (dist (torusMk fun j ↦ (s a₀ : ℝ) * x j) 0), lt_min hc (hpos_all a₀), fun a ↦ ?_⟩
    by_cases ha : a ∈ F
    · exact le_trans (min_le_right _ _) (hmin a ha)
    · have hge : c ≤ dist (torusMk fun j ↦ (s a : ℝ) * x j) 0 := by
        by_contra hlt; push Not at hlt; exact ha (hfin.mem_toFinset.mpr hlt)
      exact le_trans (min_le_left _ _) hge
  · refine ⟨c, hc, fun a ↦ ?_⟩
    by_contra hlt; push Not at hlt; exact hF ⟨a, hfin.mem_toFinset.mpr hlt⟩

/-- **Non-Bohr recurrence for totally ergodic rotations in dimension `2ℓ`**:
for every `ℓ ≥ 1` and bases `p : Fin ℓ → ℕ+` with `2 ≤ p i`, there exists a frequency vector
`x : Fin (2 * ℓ) → ℝ` which is non-resonant modulo `ℤ^{2ℓ}` (equivalently `1, x_0, ..., x_{2ℓ-1}`
are `ℚ`-linearly independent) and `ε > 0` such that
`dist (torusMk (s • x)) 0 ≥ ε` for every `s = ∏ i, (p i) ^ (n i)` (`n : Fin ℓ → ℕ+`). -/
theorem exists_nonBohrRecurrence_mulGen_fin_two_mul {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (p : Fin ℓ → ℕ+) (hp : ∀ i : Fin ℓ, 2 ≤ (p i : ℕ)) :
    ∃ x : Fin (2 * ℓ) → ℝ,
      IsNonResonantModZ x ∧
      ∃ ε : ℝ, 0 < ε ∧
        ∀ n : Fin ℓ → ℕ+,
          ε ≤ dist (torusMk fun j ↦ ((∏ i : Fin ℓ, (p i : ℕ) ^ (n i : ℕ) : ℕ) : ℝ) * x j) 0 := by
  let P : ℕ := ∏ i : Fin ℓ, (p i : ℕ)
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (P + 1)
  have hq2 : 2 ≤ q := hq_prime.two_le
  have hq_pos : 0 < q := by omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hq_ndvd : ∀ n : Fin ℓ → ℕ+, ¬ q ∣ ∏ i : Fin ℓ, (p i : ℕ) ^ (n i : ℕ) := by
    intro n hdvd
    obtain ⟨i, _, hi⟩ := prime_dvd_finset_prod hq_prime Finset.univ _ hdvd
    have hq_dvd_pi : q ∣ (p i : ℕ) := hq_prime.dvd_of_dvd_pow hi
    have hpi_le_P : (p i : ℕ) ≤ P :=
      Nat.le_of_dvd (Finset.prod_pos fun k _ ↦ by have := hp k; omega)
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    have hq_le_pi : q ≤ (p i : ℕ) := Nat.le_of_dvd (by have := hp i; omega) hq_dvd_pi
    omega
  obtain ⟨y, hy_nr, hy_fin⟩ :=
    exists_isNonResonantModZ_eventually_fract_mul_le hℓ p hp
      (δ := (2 * (q : ℝ))⁻¹) (by positivity)
  let x : Fin (2 * ℓ) → ℝ := fun j ↦ y j + (q : ℝ)⁻¹
  have hx_nr : IsNonResonantModZ x := isNonResonantModZ_add_rat hy_nr q hq_pos
  have hfin_dist :
      {n : Fin ℓ → ℕ+ |
        dist (torusMk fun j ↦ ((∏ i : Fin ℓ, (p i : ℕ) ^ (n i : ℕ) : ℕ) : ℝ) * x j) 0 <
          (2 * (q : ℝ))⁻¹}.Finite := by
    refine hy_fin.subset fun n hn j ↦ ?_
    by_contra hle; push Not at hle
    let s : ℕ := ∏ i : Fin ℓ, (p i : ℕ) ^ (n i : ℕ)
    have hfrac_q := fract_nat_div_mem_Icc hq2 (hq_ndvd n)
    have hdist_j : (2 * (q : ℝ))⁻¹ ≤ Real.distInt ((s : ℝ) * x j) := by
      have heq : (s : ℝ) * x j = (s : ℝ) * (q : ℝ)⁻¹ + (s : ℝ) * y j := by dsimp [x]; ring
      rw [heq]; exact distInt_add_fract_le_ge hqR_pos hfrac_q.1 hfrac_q.2 hle
    have hdist_le := distInt_le_dist_torusMk_zero (fun k ↦ (s : ℝ) * x k) j
    have hlt : dist (torusMk fun k ↦ (s : ℝ) * x k) 0 < (2 * (q : ℝ))⁻¹ := hn
    linarith
  obtain ⟨ε, hε_pos, hε_le⟩ :=
    exists_pos_dist_torusMk_lower_of_finite_exc (by omega : 1 ≤ 2 * ℓ) x hx_nr
      (fun n : Fin ℓ → ℕ+ ↦ ∏ i : Fin ℓ, (p i : ℕ) ^ (n i : ℕ))
      (fun n ↦ Finset.prod_pos fun i _ ↦ pow_pos (by have := hp i; omega) _)
      (by positivity) hfin_dist
  exact ⟨x, hx_nr, ε, hε_pos, hε_le⟩

/-- Euclidean (`WithLp 2`) lattice-distance form of
`Papers.arxiv_2406_01353.exists_nonBohrRecurrence_mulGen_fin_two_mul`. -/
theorem exists_nonBohrRecurrence_mulGen_fin_two_mul_euclidean {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (p : Fin ℓ → ℕ+) (hp : ∀ i : Fin ℓ, 2 ≤ (p i : ℕ)) :
    ∃ x : Fin (2 * ℓ) → ℝ,
      IsNonResonantModZ x ∧
      ∃ ε : ℝ, 0 < ε ∧
        ∀ n : Fin ℓ → ℕ+,
          ε ≤ Metric.infDist
            (WithLp.toLp 2 fun j ↦ ((∏ i : Fin ℓ, (p i : ℕ) ^ (n i : ℕ) : ℕ) : ℝ) * x j)
            (Set.range fun k : Fin (2 * ℓ) → ℤ ↦ WithLp.toLp 2 fun j ↦ (k j : ℝ)) := by
  obtain ⟨x, hx_nr, ε, hε_pos, hε_le⟩ := exists_nonBohrRecurrence_mulGen_fin_two_mul hℓ p hp
  exact ⟨x, hx_nr, ε, hε_pos, fun n ↦ le_trans (hε_le n) (dist_torusMk_zero_le_infDist_toLp _)⟩

/-- **Non-Bohr recurrence of `{2^m * 3^n}` for a totally ergodic rotation on `𝕋^4`**:
there exists `x : Fin 4 → ℝ` non-resonant modulo `ℤ^4` (equivalently `1, x_0, x_1, x_2, x_3` are
`ℚ`-linearly independent) and `ε > 0` such that `dist (torusMk (2^m * 3^n • x)) 0 ≥ ε` for all
`m, n : ℕ+`. -/
theorem exists_nonBohrRecurrence_two_three_fin4 :
    ∃ x : Fin 4 → ℝ,
      IsNonResonantModZ x ∧
      ∃ ε : ℝ, 0 < ε ∧
        ∀ m n : ℕ+,
          ε ≤ dist (torusMk fun j ↦ ((2 ^ (m : ℕ) * 3 ^ (n : ℕ) : ℕ) : ℝ) * x j) 0 := by
  let p : Fin 2 → ℕ+ := ![⟨2, by omega⟩, ⟨3, by omega⟩]
  have hp : ∀ i : Fin 2, 2 ≤ (p i : ℕ) := fun i ↦ by fin_cases i <;> simp [p]
  obtain ⟨y, hy_nr, hy_fin⟩ :=
    exists_isNonResonantModZ_eventually_fract_mul_le (ℓ := 2) (by omega) p hp
      (δ := (1 / 10 : ℝ)) (by norm_num)
  let x : Fin 4 → ℝ := fun j ↦ y j + (5 : ℝ)⁻¹
  have hx_nr : IsNonResonantModZ x := isNonResonantModZ_add_rat hy_nr 5 (by omega)
  have h5_ndvd : ∀ m n : ℕ+, ¬ 5 ∣ (2 ^ (m : ℕ) * 3 ^ (n : ℕ)) := by
    intro m n h5
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp h5 with h2 | h3
    · have : 5 ∣ 2 := (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5)) h2; omega
    · have : 5 ∣ 3 := (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5)) h3; omega
  have hfin_pair :
      {mn : ℕ+ × ℕ+ |
        dist (torusMk fun j ↦ ((2 ^ (mn.1 : ℕ) * 3 ^ (mn.2 : ℕ) : ℕ) : ℝ) * x j) 0 <
          (1 / 10 : ℝ)}.Finite := by
    let e : (Fin 2 → ℕ+) → ℕ+ × ℕ+ := fun f ↦ (f 0, f 1)
    refine (hy_fin.image e).subset fun mn hmn ↦ ?_
    refine ⟨![mn.1, mn.2], ?_, by simp [e]⟩
    intro j
    by_contra hle; push Not at hle
    have hprod_eq : (∏ i : Fin 2, (p i : ℕ) ^ ((![mn.1, mn.2] i : ℕ+) : ℕ)) =
        2 ^ (mn.1 : ℕ) * 3 ^ (mn.2 : ℕ) := by
      simp [Fin.prod_univ_two, p]
    rw [hprod_eq] at hle
    let s : ℕ := 2 ^ (mn.1 : ℕ) * 3 ^ (mn.2 : ℕ)
    have hfrac5 := fract_nat_div_mem_Icc (s := s) (q := 5) (by omega) (h5_ndvd mn.1 mn.2)
    have hdist_j : (1 / 10 : ℝ) ≤ Real.distInt ((s : ℝ) * x j) := by
      have heq : (s : ℝ) * x j = (s : ℝ) * (5 : ℝ)⁻¹ + (s : ℝ) * y j := by dsimp [x]; ring
      rw [heq, show (1 / 10 : ℝ) = (2 * (5 : ℝ))⁻¹ by norm_num]
      exact distInt_add_fract_le_ge (q := 5) (by norm_num) hfrac5.1 hfrac5.2 (by linarith)
    have hdist_le := distInt_le_dist_torusMk_zero (fun k ↦ (s : ℝ) * x k) j
    have hlt : dist (torusMk fun k ↦ (s : ℝ) * x k) 0 < (1 / 10 : ℝ) := hmn
    linarith
  obtain ⟨ε, hε_pos, hε_le⟩ :=
    exists_pos_dist_torusMk_lower_of_finite_exc (d := 4) (by omega) x hx_nr
      (fun mn : ℕ+ × ℕ+ ↦ 2 ^ (mn.1 : ℕ) * 3 ^ (mn.2 : ℕ))
      (fun mn ↦ Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _))
      (c := 1 / 10) (by norm_num) hfin_pair
  exact ⟨x, hx_nr, ε, hε_pos, fun m n ↦ hε_le (m, n)⟩

/-- Coordinatewise nearest-integer distance form of
`Papers.arxiv_2406_01353.exists_nonBohrRecurrence_two_three_fin4`. -/
theorem exists_nonBohrRecurrence_two_three_fin4_distInt :
    ∃ x : Fin 4 → ℝ,
      IsNonResonantModZ x ∧
      ∃ ε : ℝ, 0 < ε ∧
        ∀ m n : ℕ+,
          ∃ j : Fin 4, ε ≤ Real.distInt (((2 ^ (m : ℕ) * 3 ^ (n : ℕ) : ℕ) : ℝ) * x j) := by
  obtain ⟨x, hx_nr, ε, hε_pos, hε_le⟩ := exists_nonBohrRecurrence_two_three_fin4
  refine ⟨x, hx_nr, ε, hε_pos, fun m n ↦ ?_⟩
  have hle := hε_le m n
  rw [dist_torusMk_zero_eq_ciSup_distInt] at hle
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin 4 ↦ Real.distInt (((2 ^ (m : ℕ) * 3 ^ (n : ℕ) : ℕ) : ℝ) * x k))
    Finset.univ_nonempty
  exact ⟨j, le_trans hle (ciSup_le fun k ↦ hj k (Finset.mem_univ k))⟩

/-- Euclidean (`WithLp 2`) lattice-distance form of
`Papers.arxiv_2406_01353.exists_nonBohrRecurrence_two_three_fin4`. -/
theorem exists_nonBohrRecurrence_two_three_fin4_euclidean :
    ∃ x : Fin 4 → ℝ,
      IsNonResonantModZ x ∧
      ∃ ε : ℝ, 0 < ε ∧
        ∀ m n : ℕ+,
          ε ≤ Metric.infDist
            (WithLp.toLp 2 fun j ↦ ((2 ^ (m : ℕ) * 3 ^ (n : ℕ) : ℕ) : ℝ) * x j)
            (Set.range fun k : Fin 4 → ℤ ↦ WithLp.toLp 2 fun j ↦ (k j : ℝ)) := by
  obtain ⟨x, hx_nr, ε, hε_pos, hε_le⟩ := exists_nonBohrRecurrence_two_three_fin4
  exact ⟨x, hx_nr, ε, hε_pos, fun m n ↦ le_trans (hε_le m n) (dist_torusMk_zero_le_infDist_toLp _)⟩

end NonBohrRecurrence

section FailureOfHigherDimDensity

private lemma coeff_finset_sum_poly {ι : Type*} (S : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ S, f i).coeff k = ∑ i ∈ S, (f i).coeff k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

/-- **Failure of the $4$-dimensional Weyl--Furstenberg density theorem**:
there exist linear real polynomials `P : Fin 4 → Polynomial ℝ` such that every nonzero integer
linear combination `∑ j, C (c j) * P j` has an irrational non-constant coefficient, yet the
orbit `{(P_0(2^m 3^n), ..., P_3(2^m 3^n)) mod ℤ^4 : m, n ∈ ℕ+}` is not dense in
`UnitAddTorus (Fin 4)` (in fact `0` does not lie in its closure). -/
theorem exists_not_dense_poly_tuple_two_three_fin4 :
    ∃ P : Fin 4 → Polynomial ℝ,
      (∀ c : Fin 4 → ℤ, c ≠ 0 →
        ∃ k : ℕ, 0 < k ∧ Irrational ((∑ j : Fin 4, Polynomial.C (c j : ℝ) * P j).coeff k)) ∧
      (0 : UnitAddTorus (Fin 4)) ∉
        closure {z : UnitAddTorus (Fin 4) |
          ∃ m n : ℕ+, z = torusMk fun j ↦ (P j).eval ((2 ^ (m : ℕ) * 3 ^ (n : ℕ) : ℕ) : ℝ)} ∧
      ¬ Dense {z : UnitAddTorus (Fin 4) |
        ∃ m n : ℕ+, z = torusMk fun j ↦ (P j).eval ((2 ^ (m : ℕ) * 3 ^ (n : ℕ) : ℕ) : ℝ)} := by
  obtain ⟨x, hx_nr, ε, hε_pos, hε_le⟩ := exists_nonBohrRecurrence_two_three_fin4
  let P : Fin 4 → Polynomial ℝ := fun j ↦ Polynomial.C (x j) * Polynomial.X
  have hnot_mem : (0 : UnitAddTorus (Fin 4)) ∉
      closure {z : UnitAddTorus (Fin 4) |
        ∃ m n : ℕ+, z = torusMk fun j ↦ (P j).eval ((2 ^ (m : ℕ) * 3 ^ (n : ℕ) : ℕ) : ℝ)} := by
    rw [Metric.mem_closure_iff]
    push Not
    refine ⟨ε, hε_pos, ?_⟩
    rintro z ⟨m, n, rfl⟩
    rw [dist_comm]
    have heval : (fun j : Fin 4 ↦ (P j).eval ((2 ^ (m : ℕ) * 3 ^ (n : ℕ) : ℕ) : ℝ)) =
        (fun j : Fin 4 ↦ ((2 ^ (m : ℕ) * 3 ^ (n : ℕ) : ℕ) : ℝ) * x j) := by
      ext j
      dsimp only [P]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
    rw [heval]
    exact hε_le m n
  refine ⟨P, ?_, hnot_mem, fun hdense ↦ hnot_mem (hdense 0)⟩
  intro c hc
  refine ⟨1, by omega, ?_⟩
  have hcoeff : (∑ j : Fin 4, Polynomial.C (c j : ℝ) * P j).coeff 1 =
      ∑ j : Fin 4, (c j : ℝ) * x j := by
    rw [coeff_finset_sum_poly]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [P]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
  rw [hcoeff]
  rintro ⟨q, hq⟩
  have hqden : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
  have hqc : (fun j : Fin 4 ↦ (q.den : ℤ) * c j) ≠ 0 := by
    intro h0; apply hc; ext j
    exact (mul_eq_zero.mp (congr_fun h0 j)).resolve_left hqden
  have hsum : ∑ j : Fin 4, (((q.den : ℤ) * c j : ℤ) : ℝ) * x j = (q.num : ℝ) := by
    have hmul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      rw [Rat.cast_def]; field_simp [Nat.cast_ne_zero.mpr q.den_nz]
    rw [← hmul, hq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  exact hx_nr (fun j ↦ (q.den : ℤ) * c j) hqc q.num hsum

end FailureOfHigherDimDensity

end Papers.arxiv_2406_01353

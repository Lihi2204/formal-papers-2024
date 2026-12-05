module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Chalupa, Thomas A. Henzinger, Nicolas
   Mazzocchi, N. Ege Saraç, "QuAK: Quantitative Automata Kit", arXiv:2409.03569,
   https://arxiv.org/abs/2409.03569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Quantitative Automata Value Functions

This module formalizes the seven standard value functions of Section 2 of *QuAK: Quantitative
Automata Kit* (`arXiv:2409.03569`): `Inf`, `Sup`, `LimInf`, `LimSup`, `LimInfAvg`, `LimSupAvg`,
and `DSum_λ`, together with boundedness, finite-range characterizations, negation/shift duality,
and prefix-independence properties.

## Main definitions

* `Papers.arxiv_2409_03569.ValFunc`: value functions `(ℕ → ℚ) → ℝ`.
* `Papers.arxiv_2409_03569.valInf`, `valSup`, `valLimInf`, `valLimSup`, `valLimInfAvg`,
  `valLimSupAvg`, `valDSum`: the seven value functions of Section 2.
* `Papers.arxiv_2409_03569.SeqBounded`, `ValBounded`, `IsPrefixIndep`.
-/

public section

namespace Papers.arxiv_2409_03569

open Filter
open scoped BigOperators

/-- A value function maps an infinite sequence of rational weights to a real number. -/
abbrev ValFunc := (ℕ → ℚ) → ℝ

/-- The `Inf` value function: `Inf(v) = inf {vₙ | n ≥ 0}`. -/
noncomputable def valInf : ValFunc := fun v ↦ ⨅ n : ℕ, (v n : ℝ)

/-- The `Sup` value function: `Sup(v) = sup {vₙ | n ≥ 0}`. -/
noncomputable def valSup : ValFunc := fun v ↦ ⨆ n : ℕ, (v n : ℝ)

/-- The `LimInf` value function: `LimInf(v) = lim_{n→∞} inf {vᵢ | i ≥ n}`. -/
noncomputable def valLimInf : ValFunc := fun v ↦ Filter.liminf (fun n ↦ (v n : ℝ)) atTop

/-- The `LimSup` value function: `LimSup(v) = lim_{n→∞} sup {vᵢ | i ≥ n}`. -/
noncomputable def valLimSup : ValFunc := fun v ↦ Filter.limsup (fun n ↦ (v n : ℝ)) atTop

/-- Partial Cesàro average `(1 / (n + 1)) ∑_{i=0}^{n} vᵢ` of a rational weight sequence. -/
noncomputable def partialAvg (v : ℕ → ℚ) (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), (v i : ℝ)

/-- The `LimInfAvg` (lower mean-payoff) value function. -/
noncomputable def valLimInfAvg : ValFunc := fun v ↦ Filter.liminf (partialAvg v) atTop

/-- The `LimSupAvg` (upper mean-payoff) value function. -/
noncomputable def valLimSupAvg : ValFunc := fun v ↦ Filter.limsup (partialAvg v) atTop

/-- The `DSum_λ` discounted-sum value function `∑_{i ≥ 0} λ^i vᵢ`. -/
noncomputable def valDSum (lam : ℚ) : ValFunc := fun v ↦ ∑' i : ℕ, (lam : ℝ) ^ i * (v i : ℝ)

/-- A sequence of rationals is bounded between `m` and `M`. -/
def SeqBounded (v : ℕ → ℚ) (m M : ℚ) : Prop :=
  ∀ n, m ≤ v n ∧ v n ≤ M

/-- Uniform boundedness of a value function on bounded rational sequences. -/
def ValBounded (val : ValFunc) : Prop :=
  ∀ m M : ℚ, m ≤ M → ∃ L U : ℝ, ∀ v : ℕ → ℚ, SeqBounded v m M → L ≤ val v ∧ val v ≤ U

/-- Prefix-independence of a value function on bounded rational sequences. -/
def IsPrefixIndep (val : ValFunc) : Prop :=
  ∀ (v : ℕ → ℚ) (m M : ℚ), SeqBounded v m M → ∀ k : ℕ, val (fun i ↦ v (i + k)) = val v

lemma seqBounded_iff {v : ℕ → ℚ} {m M : ℚ} :
    SeqBounded v m M ↔ ∀ n, m ≤ v n ∧ v n ≤ M := Iff.rfl

lemma valBounded_iff {val : ValFunc} :
    ValBounded val ↔
      ∀ m M : ℚ, m ≤ M → ∃ L U : ℝ, ∀ v : ℕ → ℚ, SeqBounded v m M → L ≤ val v ∧ val v ≤ U :=
  Iff.rfl

lemma isPrefixIndep_iff {val : ValFunc} :
    IsPrefixIndep val ↔
      ∀ (v : ℕ → ℚ) (m M : ℚ), SeqBounded v m M → ∀ k : ℕ, val (fun i ↦ v (i + k)) = val v :=
  Iff.rfl

@[simp]
lemma valInf_const (c : ℚ) : valInf (fun _ ↦ c) = (c : ℝ) := by
  simp [valInf]

@[simp]
lemma valSup_const (c : ℚ) : valSup (fun _ ↦ c) = (c : ℝ) := by
  simp [valSup]

@[simp]
lemma valLimInf_const (c : ℚ) : valLimInf (fun _ ↦ c) = (c : ℝ) := by
  simp [valLimInf]

@[simp]
lemma valLimSup_const (c : ℚ) : valLimSup (fun _ ↦ c) = (c : ℝ) := by
  simp [valLimSup]

@[simp]
lemma partialAvg_const (c : ℚ) (n : ℕ) : partialAvg (fun _ ↦ c) n = (c : ℝ) := by
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simp only [partialAvg, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hne]

@[simp]
lemma valLimInfAvg_const (c : ℚ) : valLimInfAvg (fun _ ↦ c) = (c : ℝ) := by
  have h : partialAvg (fun _ ↦ c) = fun _ ↦ (c : ℝ) := funext (partialAvg_const c)
  rw [valLimInfAvg, h, Filter.liminf_const]

@[simp]
lemma valLimSupAvg_const (c : ℚ) : valLimSupAvg (fun _ ↦ c) = (c : ℝ) := by
  have h : partialAvg (fun _ ↦ c) = fun _ ↦ (c : ℝ) := funext (partialAvg_const c)
  rw [valLimSupAvg, h, Filter.limsup_const]

lemma seqBounded_partialAvg {v : ℕ → ℚ} {m M : ℚ} (hv : SeqBounded v m M) (n : ℕ) :
    (m : ℝ) ≤ partialAvg v n ∧ partialAvg v n ≤ (M : ℝ) := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hsum_lo : ((n + 1 : ℕ) : ℝ) * (m : ℝ) ≤ ∑ i ∈ Finset.range (n + 1), (v i : ℝ) := by
    calc ((n + 1 : ℕ) : ℝ) * (m : ℝ)
        = ∑ _i ∈ Finset.range (n + 1), (m : ℝ) := by simp
      _ ≤ ∑ i ∈ Finset.range (n + 1), (v i : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Rat.cast_le.mpr (hv i).1
  have hsum_hi : ∑ i ∈ Finset.range (n + 1), (v i : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (M : ℝ) := by
    calc ∑ i ∈ Finset.range (n + 1), (v i : ℝ)
        ≤ ∑ _i ∈ Finset.range (n + 1), (M : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Rat.cast_le.mpr (hv i).2
      _ = ((n + 1 : ℕ) : ℝ) * (M : ℝ) := by simp
  constructor
  · rw [partialAvg, ← div_eq_inv_mul, le_div_iff₀ hpos, mul_comm]
    exact hsum_lo
  · rw [partialAvg, ← div_eq_inv_mul, div_le_iff₀ hpos, mul_comm]
    exact hsum_hi

lemma valInf_bounds {v : ℕ → ℚ} {m M : ℚ} (hv : SeqBounded v m M) :
    (m : ℝ) ≤ valInf v ∧ valInf v ≤ (M : ℝ) := by
  have hbd : BddBelow (Set.range fun n ↦ (v n : ℝ)) :=
    ⟨(m : ℝ), by rintro _ ⟨n, rfl⟩; exact Rat.cast_le.mpr (hv n).1⟩
  exact ⟨le_ciInf fun n ↦ Rat.cast_le.mpr (hv n).1,
    (ciInf_le hbd 0).trans (Rat.cast_le.mpr (hv 0).2)⟩

lemma valSup_bounds {v : ℕ → ℚ} {m M : ℚ} (hv : SeqBounded v m M) :
    (m : ℝ) ≤ valSup v ∧ valSup v ≤ (M : ℝ) := by
  have hbd : BddAbove (Set.range fun n ↦ (v n : ℝ)) :=
    ⟨(M : ℝ), by rintro _ ⟨n, rfl⟩; exact Rat.cast_le.mpr (hv n).2⟩
  exact ⟨(Rat.cast_le.mpr (hv 0).1).trans (le_ciSup hbd 0),
    ciSup_le fun n ↦ Rat.cast_le.mpr (hv n).2⟩

lemma isBoundedUnder_of_bounds {f : ℕ → ℝ} {L U : ℝ} (hf : ∀ n, L ≤ f n ∧ f n ≤ U) :
    IsBoundedUnder (· ≤ ·) atTop f ∧ IsBoundedUnder (· ≥ ·) atTop f :=
  ⟨⟨U, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ (hf n).2)⟩,
   ⟨L, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ (hf n).1)⟩⟩

lemma isBoundedUnder_of_seqBounded {v : ℕ → ℚ} {m M : ℚ} (hv : SeqBounded v m M) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (v n : ℝ)) ∧
    IsBoundedUnder (· ≥ ·) atTop (fun n ↦ (v n : ℝ)) :=
  isBoundedUnder_of_bounds fun n ↦ ⟨Rat.cast_le.mpr (hv n).1, Rat.cast_le.mpr (hv n).2⟩

lemma isBoundedUnder_partialAvg_of_seqBounded {v : ℕ → ℚ} {m M : ℚ} (hv : SeqBounded v m M) :
    IsBoundedUnder (· ≤ ·) atTop (partialAvg v) ∧
    IsBoundedUnder (· ≥ ·) atTop (partialAvg v) :=
  isBoundedUnder_of_bounds fun n ↦ seqBounded_partialAvg hv n

lemma valLimInf_bounds {v : ℕ → ℚ} {m M : ℚ} (hv : SeqBounded v m M) :
    (m : ℝ) ≤ valLimInf v ∧ valLimInf v ≤ (M : ℝ) := by
  obtain ⟨hup, hlo⟩ := isBoundedUnder_of_seqBounded hv
  exact ⟨Filter.le_liminf_of_le hup.isCoboundedUnder_ge
      (Filter.Eventually.of_forall fun n ↦ Rat.cast_le.mpr (hv n).1),
    Filter.liminf_le_of_frequently_le
      (Filter.Frequently.of_forall fun n ↦ Rat.cast_le.mpr (hv n).2) hlo⟩

lemma valLimSup_bounds {v : ℕ → ℚ} {m M : ℚ} (hv : SeqBounded v m M) :
    (m : ℝ) ≤ valLimSup v ∧ valLimSup v ≤ (M : ℝ) := by
  obtain ⟨hup, hlo⟩ := isBoundedUnder_of_seqBounded hv
  exact ⟨Filter.le_limsup_of_frequently_le
      (Filter.Frequently.of_forall fun n ↦ Rat.cast_le.mpr (hv n).1) hup,
    Filter.limsup_le_of_le hlo.isCoboundedUnder_le
      (Filter.Eventually.of_forall fun n ↦ Rat.cast_le.mpr (hv n).2)⟩

lemma valLimInfAvg_bounds {v : ℕ → ℚ} {m M : ℚ} (hv : SeqBounded v m M) :
    (m : ℝ) ≤ valLimInfAvg v ∧ valLimInfAvg v ≤ (M : ℝ) := by
  obtain ⟨hup, hlo⟩ := isBoundedUnder_partialAvg_of_seqBounded hv
  exact ⟨Filter.le_liminf_of_le hup.isCoboundedUnder_ge
      (Filter.Eventually.of_forall fun n ↦ (seqBounded_partialAvg hv n).1),
    Filter.liminf_le_of_frequently_le
      (Filter.Frequently.of_forall fun n ↦ (seqBounded_partialAvg hv n).2) hlo⟩

lemma valLimSupAvg_bounds {v : ℕ → ℚ} {m M : ℚ} (hv : SeqBounded v m M) :
    (m : ℝ) ≤ valLimSupAvg v ∧ valLimSupAvg v ≤ (M : ℝ) := by
  obtain ⟨hup, hlo⟩ := isBoundedUnder_partialAvg_of_seqBounded hv
  exact ⟨Filter.le_limsup_of_frequently_le
      (Filter.Frequently.of_forall fun n ↦ (seqBounded_partialAvg hv n).1) hup,
    Filter.limsup_le_of_le hlo.isCoboundedUnder_le
      (Filter.Eventually.of_forall fun n ↦ (seqBounded_partialAvg hv n).2)⟩

lemma summable_valDSum_of_seqBounded {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1)
    {v : ℕ → ℚ} {m M : ℚ} (hv : SeqBounded v m M) :
    Summable (fun i : ℕ ↦ (lam : ℝ) ^ i * (v i : ℝ)) := by
  have hlam0 : (0 : ℝ) ≤ (lam : ℝ) := Rat.cast_nonneg.mpr h0.le
  have hlam1 : (lam : ℝ) < 1 := by exact_mod_cast h1
  let B : ℝ := max |(m : ℝ)| |(M : ℝ)|
  have hdom : Summable (fun i : ℕ ↦ (lam : ℝ) ^ i * B) :=
    (summable_geometric_of_lt_one hlam0 hlam1).mul_right B
  refine Summable.of_norm_bounded hdom fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hlam0 i)]
  gcongr
  rw [abs_le]
  have hlo : (m : ℝ) ≤ (v i : ℝ) := Rat.cast_le.mpr (hv i).1
  have hhi : (v i : ℝ) ≤ (M : ℝ) := Rat.cast_le.mpr (hv i).2
  constructor
  · have : -B ≤ -|(m : ℝ)| := neg_le_neg (le_max_left _ _)
    linarith [neg_abs_le (m : ℝ)]
  · exact hhi.trans ((le_abs_self _).trans (le_max_right _ _))

lemma valDSum_bounds {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1)
    {v : ℕ → ℚ} {m M : ℚ} (hv : SeqBounded v m M) :
    (m : ℝ) / (1 - (lam : ℝ)) ≤ valDSum lam v ∧
    valDSum lam v ≤ (M : ℝ) / (1 - (lam : ℝ)) := by
  have hlam0 : (0 : ℝ) ≤ (lam : ℝ) := Rat.cast_nonneg.mpr h0.le
  have hlam1 : (lam : ℝ) < 1 := by exact_mod_cast h1
  have hgeom : Summable (fun i : ℕ ↦ (lam : ℝ) ^ i) :=
    summable_geometric_of_lt_one hlam0 hlam1
  have hsum : Summable (fun i : ℕ ↦ (lam : ℝ) ^ i * (v i : ℝ)) :=
    summable_valDSum_of_seqBounded h0 h1 hv
  have htsum_geom : (∑' i : ℕ, (lam : ℝ) ^ i) = (1 - (lam : ℝ))⁻¹ :=
    tsum_geometric_of_lt_one hlam0 hlam1
  constructor
  · calc (m : ℝ) / (1 - (lam : ℝ))
        = (1 - (lam : ℝ))⁻¹ * (m : ℝ) := by rw [div_eq_inv_mul, mul_comm]
      _ = (∑' i : ℕ, (lam : ℝ) ^ i) * (m : ℝ) := by rw [htsum_geom]
      _ = ∑' i : ℕ, (lam : ℝ) ^ i * (m : ℝ) := (tsum_mul_right).symm
      _ ≤ ∑' i : ℕ, (lam : ℝ) ^ i * (v i : ℝ) :=
          (hgeom.mul_right (m : ℝ)).tsum_le_tsum (fun i ↦
            mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (hv i).1) (pow_nonneg hlam0 i)) hsum
  · calc ∑' i : ℕ, (lam : ℝ) ^ i * (v i : ℝ)
        ≤ ∑' i : ℕ, (lam : ℝ) ^ i * (M : ℝ) :=
          hsum.tsum_le_tsum (fun i ↦
            mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (hv i).2) (pow_nonneg hlam0 i))
            (hgeom.mul_right (M : ℝ))
      _ = (∑' i : ℕ, (lam : ℝ) ^ i) * (M : ℝ) := tsum_mul_right
      _ = (1 - (lam : ℝ))⁻¹ * (M : ℝ) := by rw [htsum_geom]
      _ = (M : ℝ) / (1 - (lam : ℝ)) := by rw [div_eq_inv_mul, mul_comm]

lemma valBounded_valInf : ValBounded valInf := fun m M _ ↦
  ⟨(m : ℝ), (M : ℝ), fun _ hv ↦ valInf_bounds hv⟩

lemma valBounded_valSup : ValBounded valSup := fun m M _ ↦
  ⟨(m : ℝ), (M : ℝ), fun _ hv ↦ valSup_bounds hv⟩

lemma valBounded_valLimInf : ValBounded valLimInf := fun m M _ ↦
  ⟨(m : ℝ), (M : ℝ), fun _ hv ↦ valLimInf_bounds hv⟩

lemma valBounded_valLimSup : ValBounded valLimSup := fun m M _ ↦
  ⟨(m : ℝ), (M : ℝ), fun _ hv ↦ valLimSup_bounds hv⟩

lemma valBounded_valLimInfAvg : ValBounded valLimInfAvg := fun m M _ ↦
  ⟨(m : ℝ), (M : ℝ), fun _ hv ↦ valLimInfAvg_bounds hv⟩

lemma valBounded_valLimSupAvg : ValBounded valLimSupAvg := fun m M _ ↦
  ⟨(m : ℝ), (M : ℝ), fun _ hv ↦ valLimSupAvg_bounds hv⟩

lemma valBounded_valDSum {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1) : ValBounded (valDSum lam) :=
  fun m M _ ↦ ⟨(m : ℝ) / (1 - (lam : ℝ)), (M : ℝ) / (1 - (lam : ℝ)),
    fun _ hv ↦ valDSum_bounds h0 h1 hv⟩

/-! ### Finite-range characterizations for `Inf`, `Sup`, `LimInf`, `LimSup` -/

lemma valInf_mem_of_finite_range {v : ℕ → ℚ} {S : Finset ℚ} (hS : ∀ n, v n ∈ S) :
    ∃ x ∈ S, valInf v = (x : ℝ) := by
  classical
  have hSne : S.Nonempty := ⟨v 0, hS 0⟩
  let m : ℚ := S.min' hSne
  let T : Finset ℚ := S.filter fun q ↦ ∃ n, v n = q
  have hTne : T.Nonempty := ⟨v 0, Finset.mem_filter.mpr ⟨hS 0, ⟨0, rfl⟩⟩⟩
  let x : ℚ := T.min' hTne
  have hxT : x ∈ T := Finset.min'_mem T hTne
  obtain ⟨hxS, n₀, hn₀⟩ := Finset.mem_filter.mp hxT
  refine ⟨x, hxS, le_antisymm ?_ ?_⟩
  · have hbdd : BddBelow (Set.range fun n ↦ (v n : ℝ)) :=
      ⟨(m : ℝ), by rintro _ ⟨n, rfl⟩; exact Rat.cast_le.mpr (Finset.min'_le _ _ (hS n))⟩
    exact (ciInf_le hbdd n₀).trans (by rw [hn₀])
  · exact le_ciInf fun n ↦ Rat.cast_le.mpr (Finset.min'_le _ _
      (Finset.mem_filter.mpr ⟨hS n, n, rfl⟩))

lemma valSup_mem_of_finite_range {v : ℕ → ℚ} {S : Finset ℚ} (hS : ∀ n, v n ∈ S) :
    ∃ x ∈ S, valSup v = (x : ℝ) := by
  classical
  have hSne : S.Nonempty := ⟨v 0, hS 0⟩
  let M : ℚ := S.max' hSne
  let T : Finset ℚ := S.filter fun q ↦ ∃ n, v n = q
  have hTne : T.Nonempty := ⟨v 0, Finset.mem_filter.mpr ⟨hS 0, ⟨0, rfl⟩⟩⟩
  let x : ℚ := T.max' hTne
  have hxT : x ∈ T := Finset.max'_mem T hTne
  obtain ⟨hxS, n₀, hn₀⟩ := Finset.mem_filter.mp hxT
  refine ⟨x, hxS, le_antisymm ?_ ?_⟩
  · exact ciSup_le fun n ↦ Rat.cast_le.mpr (Finset.le_max' _ _
      (Finset.mem_filter.mpr ⟨hS n, n, rfl⟩))
  · have hbdd : BddAbove (Set.range fun n ↦ (v n : ℝ)) :=
      ⟨(M : ℝ), by rintro _ ⟨n, rfl⟩; exact Rat.cast_le.mpr (Finset.le_max' _ _ (hS n))⟩
    exact (by rw [hn₀] : (x : ℝ) ≤ (v n₀ : ℝ)).trans (le_ciSup hbdd n₀)

lemma le_valInf_iff_of_finite_range {v : ℕ → ℚ} {S : Finset ℚ} (hS : ∀ n, v n ∈ S) (r : ℝ) :
    r ≤ valInf v ↔ ∀ n, r ≤ (v n : ℝ) := by
  have hSne : S.Nonempty := ⟨v 0, hS 0⟩
  let m : ℚ := S.min' hSne
  have hbdd : BddBelow (Set.range fun n ↦ (v n : ℝ)) :=
    ⟨(m : ℝ), by rintro _ ⟨n, rfl⟩; exact Rat.cast_le.mpr (Finset.min'_le _ _ (hS n))⟩
  exact ⟨fun h n ↦ h.trans (ciInf_le hbdd n), le_ciInf⟩

lemma le_valSup_iff_of_finite_range {v : ℕ → ℚ} {S : Finset ℚ} (hS : ∀ n, v n ∈ S) (r : ℝ) :
    r ≤ valSup v ↔ ∃ n, r ≤ (v n : ℝ) := by
  classical
  have hSne : S.Nonempty := ⟨v 0, hS 0⟩
  let M : ℚ := S.max' hSne
  have hbdd : BddAbove (Set.range fun n ↦ (v n : ℝ)) :=
    ⟨(M : ℝ), by rintro _ ⟨n, rfl⟩; exact Rat.cast_le.mpr (Finset.le_max' _ _ (hS n))⟩
  constructor
  · intro hr
    by_contra hnone
    push Not at hnone
    let T : Finset ℚ := S.filter fun q ↦ ∃ n, v n = q
    have hTne : T.Nonempty := ⟨v 0, Finset.mem_filter.mpr ⟨hS 0, 0, rfl⟩⟩
    have hmax_lt : (T.max' hTne : ℝ) < r := by
      have hqT : T.max' hTne ∈ T := Finset.max'_mem T hTne
      obtain ⟨_, n, hn⟩ := Finset.mem_filter.mp hqT
      simpa [hn] using hnone n
    have hle : valSup v ≤ (T.max' hTne : ℝ) :=
      ciSup_le fun n ↦ Rat.cast_le.mpr (Finset.le_max' _ _
        (Finset.mem_filter.mpr ⟨hS n, n, rfl⟩))
    linarith
  · rintro ⟨n, hn⟩
    exact hn.trans (le_ciSup hbdd n)

/-- On a finite-valued sequence, `valLimSup v` equals the maximum value occurring infinitely
often. -/
lemma valLimSup_mem_and_iff_of_finite_range {v : ℕ → ℚ} {S : Finset ℚ} (hS : ∀ n, v n ∈ S) :
    ∃ x ∈ S, valLimSup v = (x : ℝ) ∧
      (∃ᶠ n in atTop, v n = x) ∧ (∀ᶠ n in atTop, v n ≤ x) := by
  classical
  have hSne : S.Nonempty := ⟨v 0, hS 0⟩
  let m : ℚ := S.min' hSne
  let M : ℚ := S.max' hSne
  have hbd : SeqBounded v m M := fun n ↦
    ⟨Finset.min'_le _ _ (hS n), Finset.le_max' _ _ (hS n)⟩
  let T : Finset ℚ := S.filter fun q ↦ ∃ᶠ n in atTop, v n = q
  have hTne : T.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hfin : ∀ q ∈ S, ∀ᶠ n in atTop, v n ≠ q := by
      intro q hq
      have hnot : q ∉ T := by simp [hne]
      simp only [T, Finset.mem_filter, hq, true_and, Filter.not_frequently] at hnot
      exact hnot
    have hall : ∀ᶠ n in atTop, ∀ q ∈ S, v n ≠ q :=
      (Filter.eventually_all_finset S).mpr hfin
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall
    exact hN N le_rfl (v N) (hS N) rfl
  let x : ℚ := T.max' hTne
  have hxT : x ∈ T := Finset.max'_mem T hTne
  obtain ⟨hxS, hfreq⟩ := Finset.mem_filter.mp hxT
  have hev : ∀ᶠ n in atTop, v n ≤ x := by
    have hgt : ∀ q ∈ S, x < q → ∀ᶠ n in atTop, v n ≠ q := by
      intro q hq hxq
      by_contra hfq
      rw [Filter.not_eventually] at hfq
      have hqT : q ∈ T := Finset.mem_filter.mpr ⟨hq, hfq.mono fun _ h ↦ not_not.mp h⟩
      exact not_lt.mpr (Finset.le_max' _ _ hqT) hxq
    have hall : ∀ᶠ n in atTop, ∀ q ∈ S, x < q → v n ≠ q :=
      (Filter.eventually_all_finset S).mpr fun q hq ↦
        if hxq : x < q then (hgt q hq hxq).mono fun _ h _ ↦ h
        else Filter.Eventually.of_forall fun _ h ↦ False.elim (hxq h)
    exact hall.mono fun n hn ↦ by
      by_contra hlt
      push Not at hlt
      exact hn (v n) (hS n) hlt rfl
  obtain ⟨hup, hlo⟩ := isBoundedUnder_of_seqBounded hbd
  refine ⟨x, hxS, le_antisymm ?_ ?_, hfreq, hev⟩
  · exact Filter.limsup_le_of_le hlo.isCoboundedUnder_le
      (hev.mono fun n hn ↦ Rat.cast_le.mpr hn)
  · exact Filter.le_limsup_of_frequently_le (hfreq.mono fun n hn ↦ by rw [hn]) hup

/-- On a finite-valued sequence, `valLimInf v` equals the minimum value occurring infinitely
often. -/
lemma valLimInf_mem_and_iff_of_finite_range {v : ℕ → ℚ} {S : Finset ℚ} (hS : ∀ n, v n ∈ S) :
    ∃ x ∈ S, valLimInf v = (x : ℝ) ∧
      (∃ᶠ n in atTop, v n = x) ∧ (∀ᶠ n in atTop, x ≤ v n) := by
  classical
  have hSne : S.Nonempty := ⟨v 0, hS 0⟩
  let m : ℚ := S.min' hSne
  let M : ℚ := S.max' hSne
  have hbd : SeqBounded v m M := fun n ↦
    ⟨Finset.min'_le _ _ (hS n), Finset.le_max' _ _ (hS n)⟩
  let T : Finset ℚ := S.filter fun q ↦ ∃ᶠ n in atTop, v n = q
  have hTne : T.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hfin : ∀ q ∈ S, ∀ᶠ n in atTop, v n ≠ q := by
      intro q hq
      have hnot : q ∉ T := by simp [hne]
      simp only [T, Finset.mem_filter, hq, true_and, Filter.not_frequently] at hnot
      exact hnot
    have hall : ∀ᶠ n in atTop, ∀ q ∈ S, v n ≠ q :=
      (Filter.eventually_all_finset S).mpr hfin
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall
    exact hN N le_rfl (v N) (hS N) rfl
  let x : ℚ := T.min' hTne
  have hxT : x ∈ T := Finset.min'_mem T hTne
  obtain ⟨hxS, hfreq⟩ := Finset.mem_filter.mp hxT
  have hev : ∀ᶠ n in atTop, x ≤ v n := by
    have hlt : ∀ q ∈ S, q < x → ∀ᶠ n in atTop, v n ≠ q := by
      intro q hq hqx
      by_contra hfq
      rw [Filter.not_eventually] at hfq
      have hqT : q ∈ T := Finset.mem_filter.mpr ⟨hq, hfq.mono fun _ h ↦ not_not.mp h⟩
      exact not_lt.mpr (Finset.min'_le _ _ hqT) hqx
    have hall : ∀ᶠ n in atTop, ∀ q ∈ S, q < x → v n ≠ q :=
      (Filter.eventually_all_finset S).mpr fun q hq ↦
        if hqx : q < x then (hlt q hq hqx).mono fun _ h _ ↦ h
        else Filter.Eventually.of_forall fun _ h ↦ False.elim (hqx h)
    exact hall.mono fun n hn ↦ by
      by_contra hgt
      push Not at hgt
      exact hn (v n) (hS n) hgt rfl
  obtain ⟨hup, hlo⟩ := isBoundedUnder_of_seqBounded hbd
  refine ⟨x, hxS, le_antisymm ?_ ?_, hfreq, hev⟩
  · exact Filter.liminf_le_of_frequently_le (hfreq.mono fun n hn ↦ by rw [hn]) hlo
  · exact Filter.le_liminf_of_le hup.isCoboundedUnder_ge
      (hev.mono fun n hn ↦ Rat.cast_le.mpr hn)

lemma le_valLimSup_iff_of_finite_range {v : ℕ → ℚ} {S : Finset ℚ} (hS : ∀ n, v n ∈ S) (r : ℝ) :
    r ≤ valLimSup v ↔ ∃ᶠ n in atTop, r ≤ (v n : ℝ) := by
  obtain ⟨x, _, hval, hfreq, hev⟩ := valLimSup_mem_and_iff_of_finite_range hS
  rw [hval]
  constructor
  · intro hr
    exact hfreq.mono fun n hn ↦ hr.trans (by rw [hn])
  · intro hfr
    by_contra hlt
    push Not at hlt
    have hcontra : ∃ᶠ n in atTop, False :=
      (hfr.and_eventually hev).mono fun n ⟨h1, h2⟩ ↦ by
        have h2' : (v n : ℝ) ≤ (x : ℝ) := Rat.cast_le.mpr h2
        linarith
    exact hcontra.exists.elim fun _ h ↦ h

lemma le_valLimInf_iff_of_finite_range {v : ℕ → ℚ} {S : Finset ℚ} (hS : ∀ n, v n ∈ S) (r : ℝ) :
    r ≤ valLimInf v ↔ ∀ᶠ n in atTop, r ≤ (v n : ℝ) := by
  obtain ⟨x, _, hval, hfreq, hev⟩ := valLimInf_mem_and_iff_of_finite_range hS
  rw [hval]
  constructor
  · intro hr
    exact hev.mono fun n hn ↦ hr.trans (Rat.cast_le.mpr hn)
  · intro hevr
    by_contra hlt
    push Not at hlt
    have hcontra : ∃ᶠ n in atTop, False :=
      (hfreq.and_eventually hevr).mono fun n ⟨h1, h2⟩ ↦ by
        rw [h1] at h2
        linarith
    exact hcontra.exists.elim fun _ h ↦ h

/-! ### Algebraic & shift identities for real `liminf`/`limsup` and value functions -/

lemma liminf_neg_eq_neg_limsup {f : ℕ → ℝ}
    (hup : IsBoundedUnder (· ≤ ·) atTop f) (hlo : IsBoundedUnder (· ≥ ·) atTop f) :
    Filter.liminf (fun n ↦ -f n) atTop = -Filter.limsup f atTop := by
  rw [Filter.liminf_eq, Filter.limsup_eq]
  have hset : { a : ℝ | ∀ᶠ n in atTop, a ≤ -f n } =
      Neg.neg '' { b : ℝ | ∀ᶠ n in atTop, f n ≤ b } := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro ha
      exact ⟨-a, ha.mono fun n hn ↦ by linarith, neg_neg a⟩
    · rintro ⟨b, hb, rfl⟩
      exact hb.mono fun n hn ↦ neg_le_neg hn
  rw [hset]
  have hne : { b : ℝ | ∀ᶠ n in atTop, f n ≤ b }.Nonempty := by
    obtain ⟨U, hU⟩ := hup
    exact ⟨U, Filter.eventually_map.mp hU⟩
  have hbd_b : BddBelow { b : ℝ | ∀ᶠ n in atTop, f n ≤ b } := by
    obtain ⟨L, hL⟩ := hlo
    refine ⟨L, fun b hb ↦ ?_⟩
    obtain ⟨n, h1, h2⟩ := ((Filter.eventually_map.mp hL).and hb).exists
    exact h1.trans h2
  have hbd_a : BddAbove (Neg.neg '' { b : ℝ | ∀ᶠ n in atTop, f n ≤ b }) := by
    obtain ⟨L, hL⟩ := hbd_b
    exact ⟨-L, by rintro _ ⟨b, hb, rfl⟩; exact neg_le_neg (hL hb)⟩
  apply le_antisymm
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨b, hb, rfl⟩
    exact neg_le_neg (csInf_le hbd_b hb)
  · rw [neg_le]
    refine le_csInf hne fun b hb ↦ ?_
    have h := le_csSup hbd_a ⟨b, hb, rfl⟩
    linarith

lemma liminf_add_const {f : ℕ → ℝ} (c : ℝ)
    (hup : IsBoundedUnder (· ≤ ·) atTop f) (hlo : IsBoundedUnder (· ≥ ·) atTop f) :
    Filter.liminf (fun n ↦ f n + c) atTop = Filter.liminf f atTop + c := by
  have hup' : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ f n + c) := by
    obtain ⟨U, hU⟩ := hup
    exact ⟨U + c, Filter.eventually_map.mpr
      ((Filter.eventually_map.mp hU).mono fun n hn ↦ by linarith)⟩
  have hlo' : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ f n + c) := by
    obtain ⟨L, hL⟩ := hlo
    exact ⟨L + c, Filter.eventually_map.mpr
      ((Filter.eventually_map.mp hL).mono fun n hn ↦ by linarith)⟩
  exact ((OrderIso.addRight c).liminf_apply (f := atTop) (u := f)
    (hu := hlo) (hu_co := hup.isCoboundedUnder_ge)
    (hgu := hlo') (hgu_co := hup'.isCoboundedUnder_ge)).symm

lemma limsup_add_const {f : ℕ → ℝ} (c : ℝ)
    (hup : IsBoundedUnder (· ≤ ·) atTop f) (hlo : IsBoundedUnder (· ≥ ·) atTop f) :
    Filter.limsup (fun n ↦ f n + c) atTop = Filter.limsup f atTop + c := by
  have hup' : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ f n + c) := by
    obtain ⟨U, hU⟩ := hup
    exact ⟨U + c, Filter.eventually_map.mpr
      ((Filter.eventually_map.mp hU).mono fun n hn ↦ by linarith)⟩
  have hlo' : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ f n + c) := by
    obtain ⟨L, hL⟩ := hlo
    exact ⟨L + c, Filter.eventually_map.mpr
      ((Filter.eventually_map.mp hL).mono fun n hn ↦ by linarith)⟩
  exact ((OrderIso.addRight c).limsup_apply (f := atTop) (u := f)
    (hu := hup) (hu_co := hlo.isCoboundedUnder_le)
    (hgu := hup') (hgu_co := hlo'.isCoboundedUnder_le)).symm

lemma valInf_neg (v : ℕ → ℚ) {m M : ℚ} (hv : SeqBounded v m M) :
    valInf (fun n ↦ -v n) = -valSup v := by
  have hbd : BddAbove (Set.range fun n ↦ (v n : ℝ)) :=
    ⟨(M : ℝ), by rintro _ ⟨n, rfl⟩; exact Rat.cast_le.mpr (hv n).2⟩
  have hbd' : BddBelow (Set.range fun n ↦ -(v n : ℝ)) :=
    ⟨-(M : ℝ), by rintro _ ⟨n, rfl⟩; exact neg_le_neg (Rat.cast_le.mpr (hv n).2)⟩
  simp only [valInf, valSup, Rat.cast_neg]
  apply le_antisymm
  · rw [le_neg]
    exact ciSup_le fun n ↦ by
      have h := ciInf_le hbd' n
      linarith
  · exact le_ciInf fun n ↦ neg_le_neg (le_ciSup hbd n)

lemma valSup_neg (v : ℕ → ℚ) {m M : ℚ} (hv : SeqBounded v m M) :
    valSup (fun n ↦ -v n) = -valInf v := by
  have hneg : SeqBounded (fun n ↦ -v n) (-M) (-m) := fun n ↦
    ⟨neg_le_neg (hv n).2, neg_le_neg (hv n).1⟩
  have h := valInf_neg (fun n ↦ -v n) hneg
  have h2 : (fun n ↦ - -v n) = v := by ext n; simp
  rw [h2] at h
  linarith

lemma valLimInf_neg (v : ℕ → ℚ) {m M : ℚ} (hv : SeqBounded v m M) :
    valLimInf (fun n ↦ -v n) = -valLimSup v := by
  obtain ⟨hup, hlo⟩ := isBoundedUnder_of_seqBounded hv
  simpa only [valLimInf, valLimSup, Rat.cast_neg] using liminf_neg_eq_neg_limsup hup hlo

lemma valLimSup_neg (v : ℕ → ℚ) {m M : ℚ} (hv : SeqBounded v m M) :
    valLimSup (fun n ↦ -v n) = -valLimInf v := by
  have hneg : SeqBounded (fun n ↦ -v n) (-M) (-m) := fun n ↦
    ⟨neg_le_neg (hv n).2, neg_le_neg (hv n).1⟩
  have h := valLimInf_neg (fun n ↦ -v n) hneg
  have h2 : (fun n ↦ - -v n) = v := by ext n; simp
  rw [h2] at h
  linarith

lemma partialAvg_neg (v : ℕ → ℚ) (n : ℕ) :
    partialAvg (fun i ↦ -v i) n = -partialAvg v n := by
  simp [partialAvg, Finset.sum_neg_distrib]

lemma partialAvg_add_const (v : ℕ → ℚ) (c : ℚ) (n : ℕ) :
    partialAvg (fun i ↦ v i + c) n = partialAvg v n + (c : ℝ) := by
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simp only [partialAvg, Rat.cast_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_add]
  congr 1
  field_simp [hne]

lemma valLimInfAvg_neg (v : ℕ → ℚ) {m M : ℚ} (hv : SeqBounded v m M) :
    valLimInfAvg (fun n ↦ -v n) = -valLimSupAvg v := by
  obtain ⟨hup, hlo⟩ := isBoundedUnder_partialAvg_of_seqBounded hv
  have hfun : partialAvg (fun n ↦ -v n) = fun n ↦ -partialAvg v n := funext (partialAvg_neg v)
  rw [valLimInfAvg, valLimSupAvg, hfun]
  exact liminf_neg_eq_neg_limsup hup hlo

lemma valLimSupAvg_neg (v : ℕ → ℚ) {m M : ℚ} (hv : SeqBounded v m M) :
    valLimSupAvg (fun n ↦ -v n) = -valLimInfAvg v := by
  have hneg : SeqBounded (fun n ↦ -v n) (-M) (-m) := fun n ↦
    ⟨neg_le_neg (hv n).2, neg_le_neg (hv n).1⟩
  have h := valLimInfAvg_neg (fun n ↦ -v n) hneg
  have h2 : (fun n ↦ - -v n) = v := by ext n; simp
  rw [h2] at h
  linarith

lemma valLimInfAvg_add_const (v : ℕ → ℚ) {m M : ℚ} (hv : SeqBounded v m M) (c : ℚ) :
    valLimInfAvg (fun n ↦ v n + c) = valLimInfAvg v + (c : ℝ) := by
  obtain ⟨hup, hlo⟩ := isBoundedUnder_partialAvg_of_seqBounded hv
  have hfun : partialAvg (fun n ↦ v n + c) = fun n ↦ partialAvg v n + (c : ℝ) :=
    funext (partialAvg_add_const v c)
  rw [valLimInfAvg, valLimInfAvg, hfun]
  exact liminf_add_const (c : ℝ) hup hlo

lemma valLimSupAvg_add_const (v : ℕ → ℚ) {m M : ℚ} (hv : SeqBounded v m M) (c : ℚ) :
    valLimSupAvg (fun n ↦ v n + c) = valLimSupAvg v + (c : ℝ) := by
  obtain ⟨hup, hlo⟩ := isBoundedUnder_partialAvg_of_seqBounded hv
  have hfun : partialAvg (fun n ↦ v n + c) = fun n ↦ partialAvg v n + (c : ℝ) :=
    funext (partialAvg_add_const v c)
  rw [valLimSupAvg, valLimSupAvg, hfun]
  exact limsup_add_const (c : ℝ) hup hlo

lemma valDSum_neg (lam : ℚ) (v : ℕ → ℚ) :
    valDSum lam (fun n ↦ -v n) = -valDSum lam v := by
  simp only [valDSum, Rat.cast_neg, mul_neg, tsum_neg]

lemma isPrefixIndep_valLimInf : IsPrefixIndep valLimInf := by
  intro v _ _ _ k
  simp only [valLimInf]
  exact Filter.liminf_nat_add (fun n ↦ (v n : ℝ)) k

lemma isPrefixIndep_valLimSup : IsPrefixIndep valLimSup := by
  intro v _ _ _ k
  simp only [valLimSup]
  exact Filter.limsup_nat_add (fun n ↦ (v n : ℝ)) k

/-- If two real sequences have difference tending to `0`, they have the same `liminf`. -/
lemma liminf_eq_of_sub_tendsto_zero {f g : ℕ → ℝ}
    (hf_lo : IsBoundedUnder (· ≥ ·) atTop f) (hf_hi : IsBoundedUnder (· ≤ ·) atTop f)
    (hg_lo : IsBoundedUnder (· ≥ ·) atTop g) (hg_hi : IsBoundedUnder (· ≤ ·) atTop g)
    (hdiff : Tendsto (fun n ↦ f n - g n) atTop (nhds 0)) :
    Filter.liminf f atTop = Filter.liminf g atTop := by
  have hle : ∀ {a b : ℕ → ℝ},
      IsBoundedUnder (· ≥ ·) atTop a → IsBoundedUnder (· ≤ ·) atTop a →
      IsBoundedUnder (· ≥ ·) atTop b → IsBoundedUnder (· ≤ ·) atTop b →
      Tendsto (fun n ↦ a n - b n) atTop (nhds 0) →
      Filter.liminf a atTop ≤ Filter.liminf b atTop := by
    intro a b ha_lo _ hb_lo hb_hi hab
    apply le_of_forall_pos_le_add
    intro ε hε
    have hev : ∀ᶠ n in atTop, a n - b n < ε := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hab ε hε
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
        have := hN n hn
        rw [Real.dist_eq, sub_zero] at this
        exact (le_abs_self _).trans_lt this⟩
    have hle_ev : ∀ᶠ n in atTop, a n ≤ b n + ε := hev.mono fun n hn ↦ by linarith
    have hb_hi' : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ b n + ε) := by
      obtain ⟨M, hM⟩ := hb_hi
      exact ⟨M + ε, Filter.eventually_map.mpr
        ((Filter.eventually_map.mp hM).mono fun n hn ↦ by linarith)⟩
    have hstep : Filter.liminf a atTop ≤ Filter.liminf (fun n ↦ b n + ε) atTop :=
      Filter.liminf_le_liminf hle_ev ha_lo hb_hi'.isCoboundedUnder_ge
    rw [liminf_add_const ε hb_hi hb_lo] at hstep
    exact hstep
  have hdiff' : Tendsto (fun n ↦ g n - f n) atTop (nhds 0) := by
    simpa [neg_sub] using hdiff.neg
  exact le_antisymm (hle hf_lo hf_hi hg_lo hg_hi hdiff) (hle hg_lo hg_hi hf_lo hf_hi hdiff')

/-- If two real sequences have difference tending to `0`, they have the same `limsup`. -/
lemma limsup_eq_of_sub_tendsto_zero {f g : ℕ → ℝ}
    (hf_lo : IsBoundedUnder (· ≥ ·) atTop f) (hf_hi : IsBoundedUnder (· ≤ ·) atTop f)
    (hg_lo : IsBoundedUnder (· ≥ ·) atTop g) (hg_hi : IsBoundedUnder (· ≤ ·) atTop g)
    (hdiff : Tendsto (fun n ↦ f n - g n) atTop (nhds 0)) :
    Filter.limsup f atTop = Filter.limsup g atTop := by
  have hneg_lo : ∀ {a : ℕ → ℝ}, IsBoundedUnder (· ≤ ·) atTop a →
      IsBoundedUnder (· ≥ ·) atTop (fun n ↦ -a n) := by
    rintro a ⟨M, hM⟩
    refine ⟨-M, Filter.eventually_map.mpr ?_⟩
    exact (Filter.eventually_map.mp hM).mono fun n hn ↦ neg_le_neg hn
  have hneg_hi : ∀ {a : ℕ → ℝ}, IsBoundedUnder (· ≥ ·) atTop a →
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ -a n) := by
    rintro a ⟨m, hm⟩
    refine ⟨-m, Filter.eventually_map.mpr ?_⟩
    exact (Filter.eventually_map.mp hm).mono fun n hn ↦ neg_le_neg hn
  have hdiff_neg : Tendsto (fun n ↦ (-f n) - (-g n)) atTop (nhds 0) := by
    have : (fun n ↦ (-f n) - (-g n)) = fun n ↦ -(f n - g n) := by ext n; ring
    rw [this]
    simpa using hdiff.neg
  have hliminf := liminf_eq_of_sub_tendsto_zero
    (hneg_lo hf_hi) (hneg_hi hf_lo) (hneg_lo hg_hi) (hneg_hi hg_lo) hdiff_neg
  rw [liminf_neg_eq_neg_limsup hf_hi hf_lo, liminf_neg_eq_neg_limsup hg_hi hg_lo] at hliminf
  linarith

/-- On bounded sequences, `valLimInfAvg` is prefix-independent. -/
lemma valLimInfAvg_shift_of_seqBounded {v : ℕ → ℚ} {m M : ℚ} (hv : SeqBounded v m M) (k : ℕ) :
    valLimInfAvg (fun i ↦ v (i + k)) = valLimInfAvg v := by
  have hvk : SeqBounded (fun i ↦ v (i + k)) m M := fun i ↦ hv (i + k)
  let B : ℝ := max |(m : ℝ)| |(M : ℝ)| + 1
  have hB : ∀ i, |(v i : ℝ)| ≤ B := fun i ↦ by
    rw [abs_le]
    have hlo : (m : ℝ) ≤ (v i : ℝ) := Rat.cast_le.mpr (hv i).1
    have hhi : (v i : ℝ) ≤ (M : ℝ) := Rat.cast_le.mpr (hv i).2
    constructor <;> linarith [neg_abs_le (m : ℝ), le_abs_self (M : ℝ),
      le_max_left |(m : ℝ)| |(M : ℝ)|, le_max_right |(m : ℝ)| |(M : ℝ)|]
  have hdiff : Tendsto (fun n ↦ partialAvg (fun i ↦ v (i + k)) n - partialAvg v n)
      atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (k : ℝ) * B) / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hsum_diff :
        (∑ i ∈ Finset.range (n + 1), (v (i + k) : ℝ)) -
        (∑ i ∈ Finset.range (n + 1), (v i : ℝ)) =
        (∑ i ∈ Finset.range k, (v (i + (n + 1)) : ℝ)) -
        (∑ i ∈ Finset.range k, (v i : ℝ)) := by
      have h1 : ∑ i ∈ Finset.range (k + (n + 1)), (v i : ℝ) =
          (∑ i ∈ Finset.range k, (v i : ℝ)) +
          ∑ i ∈ Finset.range (n + 1), (v (k + i) : ℝ) := Finset.sum_range_add _ k (n + 1)
      have h2 : ∑ i ∈ Finset.range ((n + 1) + k), (v i : ℝ) =
          (∑ i ∈ Finset.range (n + 1), (v i : ℝ)) +
          ∑ i ∈ Finset.range k, (v ((n + 1) + i) : ℝ) := Finset.sum_range_add _ (n + 1) k
      have hcomm : k + (n + 1) = (n + 1) + k := Nat.add_comm _ _
      rw [hcomm] at h1
      have h3 : (∑ i ∈ Finset.range (n + 1), (v (k + i) : ℝ)) =
          ∑ i ∈ Finset.range (n + 1), (v (i + k) : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm]
      have h4 : (∑ i ∈ Finset.range k, (v ((n + 1) + i) : ℝ)) =
          ∑ i ∈ Finset.range k, (v (i + (n + 1)) : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm]
      linarith
    have hbound_num :
        |(∑ i ∈ Finset.range (n + 1), (v (i + k) : ℝ)) -
         (∑ i ∈ Finset.range (n + 1), (v i : ℝ))| ≤ 2 * (k : ℝ) * B := by
      rw [hsum_diff]
      calc |(∑ i ∈ Finset.range k, (v (i + (n + 1)) : ℝ)) -
              (∑ i ∈ Finset.range k, (v i : ℝ))|
          ≤ |∑ i ∈ Finset.range k, (v (i + (n + 1)) : ℝ)| +
            |∑ i ∈ Finset.range k, (v i : ℝ)| := abs_sub _ _
        _ ≤ (∑ i ∈ Finset.range k, |(v (i + (n + 1)) : ℝ)|) +
            (∑ i ∈ Finset.range k, |(v i : ℝ)|) :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ (∑ _i ∈ Finset.range k, B) + (∑ _i ∈ Finset.range k, B) :=
            add_le_add (Finset.sum_le_sum fun i _ ↦ hB _) (Finset.sum_le_sum fun i _ ↦ hB _)
        _ = 2 * (k : ℝ) * B := by simp; ring
    have hpa : partialAvg (fun i ↦ v (i + k)) n - partialAvg v n =
        ((n + 1 : ℕ) : ℝ)⁻¹ *
          ((∑ i ∈ Finset.range (n + 1), (v (i + k) : ℝ)) -
           (∑ i ∈ Finset.range (n + 1), (v i : ℝ))) := by
      simp only [partialAvg, mul_sub]
    rw [hpa, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    have hn' : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_succ_of_le hn)
    have hN' : (2 * (k : ℝ) * B) / ε < ((n + 1 : ℕ) : ℝ) := hN.trans hn'
    rw [div_lt_iff₀ hε] at hN'
    calc ((n + 1 : ℕ) : ℝ)⁻¹ *
            |(∑ i ∈ Finset.range (n + 1), (v (i + k) : ℝ)) -
             (∑ i ∈ Finset.range (n + 1), (v i : ℝ))|
        ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * (2 * (k : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hbound_num (inv_nonneg.mpr hpos.le)
      _ < ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * ε) := by gcongr
      _ = ε := by field_simp [hpos.ne']
  obtain ⟨h1, h2⟩ := isBoundedUnder_partialAvg_of_seqBounded hvk
  obtain ⟨h3, h4⟩ := isBoundedUnder_partialAvg_of_seqBounded hv
  exact liminf_eq_of_sub_tendsto_zero h2 h1 h4 h3 hdiff

/-- On bounded sequences, `valLimSupAvg` is prefix-independent. -/
lemma valLimSupAvg_shift_of_seqBounded {v : ℕ → ℚ} {m M : ℚ} (hv : SeqBounded v m M) (k : ℕ) :
    valLimSupAvg (fun i ↦ v (i + k)) = valLimSupAvg v := by
  have hneg : SeqBounded (fun i ↦ -v i) (-M) (-m) := fun i ↦
    ⟨neg_le_neg (hv i).2, neg_le_neg (hv i).1⟩
  have h := valLimInfAvg_shift_of_seqBounded hneg k
  have hvk : SeqBounded (fun i ↦ v (i + k)) m M := fun i ↦ hv (i + k)
  have h1 : valLimInfAvg (fun i ↦ -v (i + k)) = -valLimSupAvg (fun i ↦ v (i + k)) :=
    valLimInfAvg_neg (fun i ↦ v (i + k)) hvk
  have h2 : valLimInfAvg (fun i ↦ -v i) = -valLimSupAvg v := valLimInfAvg_neg v hv
  linarith

lemma isPrefixIndep_valLimInfAvg : IsPrefixIndep valLimInfAvg :=
  fun _ _ _ hv k ↦ valLimInfAvg_shift_of_seqBounded hv k

lemma isPrefixIndep_valLimSupAvg : IsPrefixIndep valLimSupAvg :=
  fun _ _ _ hv k ↦ valLimSupAvg_shift_of_seqBounded hv k

/-! ### Additional semantic API lemmas for downstream modules -/

lemma valInf_eq_iInf (v : ℕ → ℚ) : valInf v = ⨅ n : ℕ, (v n : ℝ) := by
  simp [valInf]

lemma valLimSup_congr_of_eventually_eq {v₁ v₂ : ℕ → ℚ} (h : ∀ᶠ n in atTop, v₁ n = v₂ n) :
    valLimSup v₁ = valLimSup v₂ :=
  Filter.limsup_congr (h.mono fun _ hn ↦ by rw [hn])

lemma valLimInf_congr_of_eventually_eq {v₁ v₂ : ℕ → ℚ} (h : ∀ᶠ n in atTop, v₁ n = v₂ n) :
    valLimInf v₁ = valLimInf v₂ :=
  Filter.liminf_congr (h.mono fun _ hn ↦ by rw [hn])

lemma valLimSup_le_of_eventually_le {v : ℕ → ℚ} {m M : ℚ} (hv : SeqBounded v m M) {c : ℝ}
    (h : ∀ᶠ n in atTop, (v n : ℝ) ≤ c) : valLimSup v ≤ c := by
  obtain ⟨_, hlo⟩ := isBoundedUnder_of_seqBounded hv
  exact Filter.limsup_le_of_le hlo.isCoboundedUnder_le h

lemma valLimInf_le_of_frequently_le {v : ℕ → ℚ} {m M : ℚ} (hv : SeqBounded v m M) {c : ℝ}
    (h : ∃ᶠ n in atTop, (v n : ℝ) ≤ c) : valLimInf v ≤ c := by
  obtain ⟨_, hlo⟩ := isBoundedUnder_of_seqBounded hv
  exact Filter.liminf_le_of_frequently_le h hlo

lemma valLimInfAvg_le_valLimSupAvg {v : ℕ → ℚ} {m M : ℚ} (hv : SeqBounded v m M) :
    valLimInfAvg v ≤ valLimSupAvg v := by
  obtain ⟨hup, hlo⟩ := isBoundedUnder_partialAvg_of_seqBounded hv
  exact Filter.liminf_le_limsup hup hlo

lemma valLimSupAvg_le_of_eventually_partialAvg_le {v : ℕ → ℚ} {m M : ℚ} (hv : SeqBounded v m M)
    {c : ℝ} (h : ∀ᶠ n in atTop, partialAvg v n ≤ c) : valLimSupAvg v ≤ c := by
  obtain ⟨_, hlo⟩ := isBoundedUnder_partialAvg_of_seqBounded hv
  exact Filter.limsup_le_of_le hlo.isCoboundedUnder_le h

lemma le_valLimInfAvg_of_eventually_le_partialAvg {v : ℕ → ℚ} {m M : ℚ} (hv : SeqBounded v m M)
    {c : ℝ} (h : ∀ᶠ n in atTop, c ≤ partialAvg v n) : c ≤ valLimInfAvg v := by
  obtain ⟨hup, _⟩ := isBoundedUnder_partialAvg_of_seqBounded hv
  exact Filter.le_liminf_of_le hup.isCoboundedUnder_ge h

/-- Adding a bounded telescoping difference `h(i + 1) - h(i)` preserves `valLimInfAvg`. -/
lemma valLimInfAvg_eq_of_telescoping {v₁ v₂ h : ℕ → ℚ} {m₁ M₁ m₂ M₂ mh Mh : ℚ}
    (hv₁ : SeqBounded v₁ m₁ M₁) (hv₂ : SeqBounded v₂ m₂ M₂) (hh : SeqBounded h mh Mh)
    (htel : ∀ i : ℕ, v₂ i = v₁ i + (h (i + 1) - h i)) :
    valLimInfAvg v₂ = valLimInfAvg v₁ := by
  have hB : ∀ i : ℕ, |(h i : ℝ)| ≤ max |(mh : ℝ)| |(Mh : ℝ)| := fun i ↦
    abs_le_max_abs_abs (Rat.cast_le.mpr (hh i).1) (Rat.cast_le.mpr (hh i).2)
  set B : ℝ := max |(mh : ℝ)| |(Mh : ℝ)|
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg _) (le_max_left _ _)
  have hdiff : Tendsto (fun n ↦ partialAvg v₂ n - partialAvg v₁ n) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * B) / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hsum : (∑ i ∈ Finset.range (n + 1), (v₂ i : ℝ)) -
        (∑ i ∈ Finset.range (n + 1), (v₁ i : ℝ)) = (h (n + 1) : ℝ) - (h 0 : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i : ℕ, (v₂ i : ℝ) - (v₁ i : ℝ) = (h (i + 1) : ℝ) - (h i : ℝ) := fun i ↦ by
        have := congrArg (Rat.cast (K := ℝ)) (htel i)
        push_cast at this
        linarith
      simp_rw [hterm]
      exact Finset.sum_range_sub (fun i ↦ (h i : ℝ)) (n + 1)
    have hpa : partialAvg v₂ n - partialAvg v₁ n =
        ((n + 1 : ℕ) : ℝ)⁻¹ * ((h (n + 1) : ℝ) - (h 0 : ℝ)) := by
      simp only [partialAvg, ← mul_sub, hsum]
    rw [hpa, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    have habs : |(h (n + 1) : ℝ) - (h 0 : ℝ)| ≤ 2 * B := by
      calc |(h (n + 1) : ℝ) - (h 0 : ℝ)|
          ≤ |(h (n + 1) : ℝ)| + |(h 0 : ℝ)| := abs_sub _ _
        _ ≤ B + B := add_le_add (hB (n + 1)) (hB 0)
        _ = 2 * B := by ring
    have hn' : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_succ_of_le hn)
    have hN' : (2 * B) / ε < ((n + 1 : ℕ) : ℝ) := hN.trans hn'
    rw [div_lt_iff₀ hε] at hN'
    calc ((n + 1 : ℕ) : ℝ)⁻¹ * |(h (n + 1) : ℝ) - (h 0 : ℝ)|
        ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * (2 * B) :=
          mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hpos.le)
      _ < ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * ε) := by gcongr
      _ = ε := by field_simp [hpos.ne']
  obtain ⟨h1, h2⟩ := isBoundedUnder_partialAvg_of_seqBounded hv₂
  obtain ⟨h3, h4⟩ := isBoundedUnder_partialAvg_of_seqBounded hv₁
  exact liminf_eq_of_sub_tendsto_zero h2 h1 h4 h3 hdiff

/-- Adding a bounded telescoping difference `h(i + 1) - h(i)` preserves `valLimSupAvg`. -/
lemma valLimSupAvg_eq_of_telescoping {v₁ v₂ h : ℕ → ℚ} {m₁ M₁ m₂ M₂ mh Mh : ℚ}
    (hv₁ : SeqBounded v₁ m₁ M₁) (hv₂ : SeqBounded v₂ m₂ M₂) (hh : SeqBounded h mh Mh)
    (htel : ∀ i : ℕ, v₂ i = v₁ i + (h (i + 1) - h i)) :
    valLimSupAvg v₂ = valLimSupAvg v₁ := by
  have hneg₁ : SeqBounded (fun i ↦ -v₁ i) (-M₁) (-m₁) :=
    fun i ↦ ⟨neg_le_neg (hv₁ i).2, neg_le_neg (hv₁ i).1⟩
  have hneg₂ : SeqBounded (fun i ↦ -v₂ i) (-M₂) (-m₂) :=
    fun i ↦ ⟨neg_le_neg (hv₂ i).2, neg_le_neg (hv₂ i).1⟩
  have hnegh : SeqBounded (fun i ↦ -h i) (-Mh) (-mh) :=
    fun i ↦ ⟨neg_le_neg (hh i).2, neg_le_neg (hh i).1⟩
  have htel_neg : ∀ i : ℕ, -v₂ i = -v₁ i + (-h (i + 1) - -h i) := fun i ↦ by
    have := htel i; linarith
  have hlim := valLimInfAvg_eq_of_telescoping hneg₁ hneg₂ hnegh htel_neg
  rw [valLimInfAvg_neg v₂ hv₂, valLimInfAvg_neg v₁ hv₁] at hlim
  linarith

/-- On a periodic rational sequence of period `p > 0`, `partialAvg` converges to the period mean. -/
lemma tendsto_partialAvg_periodic {v : ℕ → ℚ} {p : ℕ} (hp : 0 < p)
    (hper : ∀ k r : ℕ, r < p → v (k * p + r) = v r) :
    Tendsto (partialAvg v) atTop (nhds ((∑ i ∈ Finset.range p, (v i : ℝ)) / (p : ℝ))) := by
  set S : ℝ := ∑ i ∈ Finset.range p, (v i : ℝ)
  set μ : ℝ := S / (p : ℝ)
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ i < p, |(v i : ℝ)| ≤ B := by
    let s : Finset ℝ := (Finset.range p).image fun i ↦ |(v i : ℝ)|
    have hsne : s.Nonempty := ⟨|(v 0 : ℝ)|, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩⟩
    exact ⟨s.max' hsne, le_trans (abs_nonneg _) (Finset.le_max' s _ (Finset.mem_image.mpr
      ⟨0, Finset.mem_range.mpr hp, rfl⟩)),
      fun i hi ↦ Finset.le_max' s _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)⟩
  obtain ⟨B, hB0, hB_le⟩ := hB
  have hsum_blocks : ∀ q : ℕ, ∑ i ∈ Finset.range (q * p), (v i : ℝ) = (q : ℝ) * S := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hmul : (q + 1) * p = q * p + p := by ring
      rw [hmul, Finset.sum_range_add, ih]
      have hblk : ∑ i ∈ Finset.range p, (v (q * p + i) : ℝ) = S :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hper q i (Finset.mem_range.mp hi)]
      rw [hblk]
      push_cast
      ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (p : ℝ) * B) / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  let q := (n + 1) / p
  let r := (n + 1) % p
  have hr_lt : r < p := Nat.mod_lt (n + 1) hp
  have hdiv : q * p + r = n + 1 := by
    change ((n + 1) / p) * p + (n + 1) % p = n + 1
    rw [mul_comm]
    exact Nat.div_add_mod (n + 1) p
  have hsum_n : ∑ i ∈ Finset.range (n + 1), (v i : ℝ) =
      (q : ℝ) * S + ∑ i ∈ Finset.range r, (v i : ℝ) := by
    rw [← hdiv, Finset.sum_range_add, hsum_blocks q]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [hper q i ((Finset.mem_range.mp hi).trans hr_lt)]
  have hS_bound : |S| ≤ (p : ℝ) * B := by
    calc |S| ≤ ∑ i ∈ Finset.range p, |(v i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range p, B := Finset.sum_le_sum fun i hi ↦ hB_le i (Finset.mem_range.mp hi)
      _ = (p : ℝ) * B := by simp
  have hr_bound : |∑ i ∈ Finset.range r, (v i : ℝ)| ≤ (p : ℝ) * B := by
    calc |∑ i ∈ Finset.range r, (v i : ℝ)|
        ≤ ∑ i ∈ Finset.range r, |(v i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range r, B := Finset.sum_le_sum fun i hi ↦
          hB_le i ((Finset.mem_range.mp hi).trans hr_lt)
      _ = (r : ℝ) * B := by simp
      _ ≤ (p : ℝ) * B := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr_lt.le) hB0
  have hdiff_eq : partialAvg v n - μ =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ((∑ i ∈ Finset.range r, (v i : ℝ)) - (r : ℝ) * μ) := by
    have hdivR : ((n + 1 : ℕ) : ℝ) = (q : ℝ) * (p : ℝ) + (r : ℝ) := by exact_mod_cast hdiv.symm
    have hqS : (q : ℝ) * S = (q : ℝ) * (p : ℝ) * μ := by
      simp only [μ]; field_simp [hpR.ne']
    rw [partialAvg, hsum_n, hqS]
    field_simp [hpos.ne']
    rw [hdivR]
    ring
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  have hμ_le : |(r : ℝ) * μ| ≤ (p : ℝ) * B := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
    have hμB : |μ| ≤ B := by
      simp only [μ, abs_div, abs_of_pos hpR]
      rw [div_le_iff₀ hpR]
      linarith [hS_bound]
    calc (r : ℝ) * |μ| ≤ (p : ℝ) * |μ| :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr_lt.le) (abs_nonneg _)
      _ ≤ (p : ℝ) * B := mul_le_mul_of_nonneg_left hμB hpR.le
  have hnum : |(∑ i ∈ Finset.range r, (v i : ℝ)) - (r : ℝ) * μ| ≤ 2 * (p : ℝ) * B := by
    calc |(∑ i ∈ Finset.range r, (v i : ℝ)) - (r : ℝ) * μ|
        ≤ |∑ i ∈ Finset.range r, (v i : ℝ)| + |(r : ℝ) * μ| := abs_sub _ _
      _ ≤ (p : ℝ) * B + (p : ℝ) * B := add_le_add hr_bound hμ_le
      _ = 2 * (p : ℝ) * B := by ring
  have hn' : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_succ_of_le hn)
  have hN' : (2 * (p : ℝ) * B) / ε < ((n + 1 : ℕ) : ℝ) := hN.trans hn'
  rw [div_lt_iff₀ hε] at hN'
  calc ((n + 1 : ℕ) : ℝ)⁻¹ * |(∑ i ∈ Finset.range r, (v i : ℝ)) - (r : ℝ) * μ|
      ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * (2 * (p : ℝ) * B) :=
        mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hpos.le)
    _ < ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * ε) := by gcongr
    _ = ε := by field_simp [hpos.ne']

lemma partialAvg_eq_div (v : ℕ → ℚ) (n : ℕ) :
    partialAvg v n = (∑ i ∈ Finset.range (n + 1), (v i : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
  rw [partialAvg, div_eq_inv_mul]

lemma valLimInfAvg_eq_of_tendsto {v : ℕ → ℚ} {c : ℝ}
    (h : Tendsto (partialAvg v) atTop (nhds c)) : valLimInfAvg v = c :=
  h.liminf_eq

lemma valLimSupAvg_eq_of_tendsto {v : ℕ → ℚ} {c : ℝ}
    (h : Tendsto (partialAvg v) atTop (nhds c)) : valLimSupAvg v = c :=
  h.limsup_eq

lemma valLimInfAvg_periodic {v : ℕ → ℚ} {p : ℕ} (hp : 0 < p)
    (hper : ∀ k r : ℕ, r < p → v (k * p + r) = v r) :
    valLimInfAvg v = (∑ i ∈ Finset.range p, (v i : ℝ)) / (p : ℝ) :=
  (tendsto_partialAvg_periodic hp hper).liminf_eq

lemma valLimSupAvg_periodic {v : ℕ → ℚ} {p : ℕ} (hp : 0 < p)
    (hper : ∀ k r : ℕ, r < p → v (k * p + r) = v r) :
    valLimSupAvg v = (∑ i ∈ Finset.range p, (v i : ℝ)) / (p : ℝ) :=
  (tendsto_partialAvg_periodic hp hper).limsup_eq

/-- Prefix sensitivity bound for `valDSum lam`: two bounded sequences agreeing on `< N` differ in
discounted sum by at most `(λ^N / (1 - λ)) * (M - m)`. -/
lemma valDSum_prefix_diff_le {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1)
    {v₁ v₂ : ℕ → ℚ} {m M : ℚ} (hv₁ : SeqBounded v₁ m M) (hv₂ : SeqBounded v₂ m M)
    (N : ℕ) (hpre : ∀ i < N, v₁ i = v₂ i) :
    |valDSum lam v₁ - valDSum lam v₂| ≤
      ((lam : ℝ) ^ N / (1 - (lam : ℝ))) * ((M : ℝ) - (m : ℝ)) := by
  have hlam0 : (0 : ℝ) ≤ (lam : ℝ) := Rat.cast_nonneg.mpr h0.le
  have hlam1 : (lam : ℝ) < 1 := by exact_mod_cast h1
  have hs₁ := summable_valDSum_of_seqBounded h0 h1 hv₁
  have hs₂ := summable_valDSum_of_seqBounded h0 h1 hv₂
  have hsub : valDSum lam v₁ - valDSum lam v₂ =
      ∑' i : ℕ, (lam : ℝ) ^ (i + N) * ((v₁ (i + N) : ℝ) - (v₂ (i + N) : ℝ)) := by
    rw [valDSum, valDSum, ← hs₁.tsum_sub hs₂]
    have hrew : (fun i : ℕ ↦ (lam : ℝ) ^ i * (v₁ i : ℝ) - (lam : ℝ) ^ i * (v₂ i : ℝ)) =
        fun i : ℕ ↦ (lam : ℝ) ^ i * ((v₁ i : ℝ) - (v₂ i : ℝ)) := by ext i; ring
    rw [hrew]
    have hzero : ∀ i < N, (lam : ℝ) ^ i * ((v₁ i : ℝ) - (v₂ i : ℝ)) = 0 := fun i hi ↦ by
      rw [hpre i hi, sub_self, mul_zero]
    have hsplit := (hs₁.sub hs₂).sum_add_tsum_nat_add N
    simp_rw [← mul_sub] at hsplit
    rw [Finset.sum_eq_zero (fun i hi ↦ hzero i (Finset.mem_range.mp hi)), zero_add] at hsplit
    exact hsplit.symm
  rw [hsub]
  have hMm : (0 : ℝ) ≤ (M : ℝ) - (m : ℝ) := by
    have := (seqBounded_iff.mp hv₁ 0).1.trans (seqBounded_iff.mp hv₁ 0).2
    have : (m : ℝ) ≤ (M : ℝ) := Rat.cast_le.mpr this
    linarith
  have hgeom_shift : Summable (fun i : ℕ ↦ (lam : ℝ) ^ (i + N) * ((M : ℝ) - (m : ℝ))) := by
    have : (fun i : ℕ ↦ (lam : ℝ) ^ (i + N) * ((M : ℝ) - (m : ℝ))) =
        fun i : ℕ ↦ ((lam : ℝ) ^ N * ((M : ℝ) - (m : ℝ))) * (lam : ℝ) ^ i := by
      ext i; rw [pow_add]; ring
    rw [this]
    exact (summable_geometric_of_lt_one hlam0 hlam1).mul_left _
  have hterm : ∀ i : ℕ, |(lam : ℝ) ^ (i + N) * ((v₁ (i + N) : ℝ) - (v₂ (i + N) : ℝ))| ≤
      (lam : ℝ) ^ (i + N) * ((M : ℝ) - (m : ℝ)) := fun i ↦ by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hlam0 _)]
    gcongr
    rw [abs_le]
    have h1lo : (m : ℝ) ≤ (v₁ (i + N) : ℝ) := Rat.cast_le.mpr (seqBounded_iff.mp hv₁ _).1
    have h1hi : (v₁ (i + N) : ℝ) ≤ (M : ℝ) := Rat.cast_le.mpr (seqBounded_iff.mp hv₁ _).2
    have h2lo : (m : ℝ) ≤ (v₂ (i + N) : ℝ) := Rat.cast_le.mpr (seqBounded_iff.mp hv₂ _).1
    have h2hi : (v₂ (i + N) : ℝ) ≤ (M : ℝ) := Rat.cast_le.mpr (seqBounded_iff.mp hv₂ _).2
    constructor <;> linarith
  have habs_le : |∑' i : ℕ, (lam : ℝ) ^ (i + N) * ((v₁ (i + N) : ℝ) - (v₂ (i + N) : ℝ))| ≤
      ∑' i : ℕ, (lam : ℝ) ^ (i + N) * ((M : ℝ) - (m : ℝ)) := by
    have hs_abs : Summable (fun i : ℕ ↦
        |(lam : ℝ) ^ (i + N) * ((v₁ (i + N) : ℝ) - (v₂ (i + N) : ℝ))|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm hgeom_shift
    have hs_norm : Summable (fun i : ℕ ↦
        ‖(lam : ℝ) ^ (i + N) * ((v₁ (i + N) : ℝ) - (v₂ (i + N) : ℝ))‖) := by
      simpa [Real.norm_eq_abs] using hs_abs
    have hnorm := norm_tsum_le_tsum_norm hs_norm
    simp only [Real.norm_eq_abs] at hnorm
    exact hnorm.trans (hs_abs.tsum_le_tsum hterm hgeom_shift)
  refine habs_le.trans ?_
  have hcalc : (∑' i : ℕ, (lam : ℝ) ^ (i + N) * ((M : ℝ) - (m : ℝ))) =
      ((lam : ℝ) ^ N / (1 - (lam : ℝ))) * ((M : ℝ) - (m : ℝ)) := by
    have : (fun i : ℕ ↦ (lam : ℝ) ^ (i + N) * ((M : ℝ) - (m : ℝ))) =
        fun i : ℕ ↦ ((lam : ℝ) ^ N * ((M : ℝ) - (m : ℝ))) * (lam : ℝ) ^ i := by
      ext i; rw [pow_add]; ring
    rw [this, tsum_mul_left, tsum_geometric_of_lt_one hlam0 hlam1]
    ring
  rw [hcalc]

end Papers.arxiv_2409_03569

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Alexandru Zaharescu, "On
   the trajectories of a particle in a translation invariant involutive field",
   arXiv:2403.14894, https://arxiv.org/abs/2403.14894. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Papers.arxiv_2403_14894.LTrajectories

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Residue-Class Densities of Represented Integers on Parabolic $L$-Trajectories

This module formalizes the residue-class counting functions $N_L(l, p; T)$, the limit densities
$\mathrm{dens}_L(l, p)$, the exact discrepancy estimates modulo primes $p$, and the complete
classification of limit densities modulo $p$ from Cristian Cobeli and Alexandru Zaharescu, *On the
trajectories of a particle in a translation invariant involutive field*
(`TrajectoriesArXiv.tex`, `arXiv:2403.14894`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_14894.numTriLe`, `Papers.arxiv_2403_14894.repLCountTotal`,
  `Papers.arxiv_2403_14894.countLMod`, `Papers.arxiv_2403_14894.densityLRatio`,
  `Papers.arxiv_2403_14894.densityL`:
  the counting functions $\#(\mathscr{R}_L(0, 0) \cap [0, T])$ and $N_L(l, p; T)$, their finite
  ratios, and the limit density $\mathrm{dens}_L(l, p)$.
- `Papers.arxiv_2403_14894.discMod`, `Papers.arxiv_2403_14894.tri_zmod_eq_iff`,
  `Papers.arxiv_2403_14894.legendreSym_discMod_eq`:
  completing the square $(k + 2^{-1})^2 \equiv 2l + 2^{-2} \pmod{p}$ and identification of the
  Legendre symbol with $\left(\frac{8l + 1}{p}\right)$.
- `Papers.arxiv_2403_14894.countLMod_two_discrepancy`,
  `Papers.arxiv_2403_14894.countLMod_odd_nonresidue`,
  `Papers.arxiv_2403_14894.countLMod_odd_apex_sub_qr_discrepancy`,
  `Papers.arxiv_2403_14894.countLMod_odd_qr_discrepancy`:
  exact periodic discrepancy estimates modulo $2$ and odd primes $p \ge 3$.
- `Papers.arxiv_2403_14894.theoremLmodp_two_tendsto`,
  `Papers.arxiv_2403_14894.theoremLmodp_two`,
  `Papers.arxiv_2403_14894.theoremLmodp_odd_tendsto`,
  `Papers.arxiv_2403_14894.theoremLmodp_odd`:
  Theorem `\label{TheoremLmodp}` giving exact limit densities modulo every prime $p$.
- `Papers.arxiv_2403_14894.countLMod_three_discrepancy`,
  `Papers.arxiv_2403_14894.densityL_three`,
  `Papers.arxiv_2403_14894.countLMod_five_discrepancy`,
  `Papers.arxiv_2403_14894.densityL_five`,
  `Papers.arxiv_2403_14894.apex_examples`,
  `Papers.arxiv_2403_14894.nonzero_density_mod_17`:
  explicit cases $p = 3, 5$, the exceptional residue classes for $p = 13, 17, 37, 101$, and the
  nonzero-density classes modulo $17$.

## Source correspondence

* `TrajectoriesArXiv.tex` (`arXiv:2403.14894`):
  * `\eqref{eqN}`, `\eqref{eqLimitDensity}`: `repLCountTotal`, `countLMod`, `densityLRatio`,
    `densityL`.
  * `\label{TheoremLmodp}` (1), `\label{SectionLDensities}` ($p = 2$):
    `countLMod_two_discrepancy`, `theoremLmodp_two_tendsto`, `theoremLmodp_two`.
  * `\label{SectionLDensities}` ($p = 3, 5$): `countLMod_three_discrepancy`, `densityL_three`,
    `countLMod_five_discrepancy`, `densityL_five`.
  * `\eqref{eqpatrat}`: `discMod`, `tri_zmod_eq_iff`, `tri_zmod_eq_iff_eight`.
  * `\eqref{eqNLpl}`: `countLMod_odd_nonresidue`, `countLMod_odd_apex_sub_qr_discrepancy`,
    `countLMod_odd_qr_discrepancy`.
  * `\label{TheoremLmodp}` (2), `\eqref{eqdensLpl}`: `theoremLmodp_odd_tendsto`,
    `theoremLmodp_odd`.
  * `\label{FigureParabola-BarColor-mod17}`, `\label{FigureHistograms13101}`:
    `apex_examples`, `nonzero_density_mod_17`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_14894

section CountingFunctions

/-- The number of indices `k : ℕ` with `tri k ≤ T`. -/
def numTriLe (T : ℕ) : ℕ :=
  ((Finset.range (T + 2)).filter (fun k ↦ tri k ≤ (T : ℤ))).card

/-- Defining formula for `numTriLe`. -/
theorem numTriLe_def :
    numTriLe = fun T : ℕ ↦ ((Finset.range (T + 2)).filter (fun k ↦ tri k ≤ (T : ℤ))).card := by
  rfl

/-- Evaluation formula for `numTriLe`. -/
theorem numTriLe_apply (T : ℕ) :
    numTriLe T = ((Finset.range (T + 2)).filter (fun k ↦ tri k ≤ (T : ℤ))).card := by
  rfl

/-- For every `k ≥ T + 1`, the triangular number `tri k` strictly exceeds `T`. -/
theorem tri_gt_of_succ_le {T k : ℕ} (hk : T + 1 ≤ k) : (T : ℤ) < tri k := by
  have h2 := two_mul_tri k
  have hk' : (T : ℤ) + 1 ≤ (k : ℤ) := by exact_mod_cast hk
  nlinarith

/-- The inequality `tri k ≤ T` holds if and only if `k < numTriLe T`. -/
theorem tri_le_iff_lt_numTriLe (T k : ℕ) : tri k ≤ (T : ℤ) ↔ k < numTriLe T := by
  classical
  have hex : ∃ n : ℕ, (T : ℤ) < tri n := ⟨T + 1, tri_gt_of_succ_le le_rfl⟩
  let m : ℕ := Nat.find hex
  have hm_spec : (T : ℤ) < tri m := Nat.find_spec hex
  have hm_le : m ≤ T + 1 := Nat.find_min' hex (tri_gt_of_succ_le le_rfl)
  have hiff : ∀ n : ℕ, tri n ≤ (T : ℤ) ↔ n < m := fun n ↦
    ⟨fun hle ↦ by
        by_contra hge
        have htri := tri_strictMono.monotone (Nat.le_of_not_lt hge)
        linarith,
      fun hlt ↦ by have := Nat.find_min hex hlt; linarith⟩
  have hset : (Finset.range (T + 2)).filter (fun n ↦ tri n ≤ (T : ℤ)) = Finset.range m := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range, hiff]
    exact ⟨And.right, fun hn ↦ ⟨lt_of_lt_of_le hn (Nat.le_succ_of_le hm_le), hn⟩⟩
  rw [numTriLe_apply, hset, Finset.card_range]
  exact hiff k

/-- For every `T : ℕ`, `0 < numTriLe T` since `tri 0 = 0 ≤ T`. -/
theorem numTriLe_pos (T : ℕ) : 0 < numTriLe T := by
  rw [← tri_le_iff_lt_numTriLe]; simp

/-- `numTriLe` is monotone in `T`. -/
theorem numTriLe_mono : Monotone numTriLe := by
  intro T₁ T₂ hle
  by_contra hlt
  have h1 := (tri_le_iff_lt_numTriLe T₁ _).mpr (Nat.lt_of_not_ge hlt)
  have h2 : (T₁ : ℤ) ≤ (T₂ : ℤ) := by exact_mod_cast hle
  exact lt_irrefl _ ((tri_le_iff_lt_numTriLe T₂ _).mp (h1.trans h2))

/-- Evaluating `numTriLe` at the `m`-th triangular number yields `m + 1`. -/
theorem numTriLe_tri_toNat (m : ℕ) : numTriLe (tri m).toNat = m + 1 := by
  have hto : ((tri m).toNat : ℤ) = tri m := Int.toNat_of_nonneg (tri_nonneg m)
  apply le_antisymm
  · by_contra hgt
    have hle := (tri_le_iff_lt_numTriLe (tri m).toNat (m + 1)).mpr (Nat.lt_of_not_ge hgt)
    have hst : tri m < tri (m + 1) := tri_strictMono (Nat.lt_succ_self m)
    linarith
  · exact (tri_le_iff_lt_numTriLe (tri m).toNat m).mp (by rw [hto])

/-- As `T → ∞`, `numTriLe T` tends to `+∞` in `ℝ`. -/
theorem tendsto_numTriLe_atTop :
    Filter.Tendsto (fun T : ℕ ↦ (numTriLe T : ℝ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨m, hm⟩ := exists_nat_gt b
  refine ⟨(tri m).toNat, fun T hT ↦ ?_⟩
  have hcast : ((m + 1 : ℕ) : ℝ) ≤ (numTriLe T : ℝ) := by
    exact_mod_cast (numTriLe_tri_toNat m ▸ numTriLe_mono hT : m + 1 ≤ numTriLe T)
  push_cast at hcast; linarith

/-- Total count `#(repIntL (0, 0) ∩ (-∞, T])` of represented integers at most `T`. -/
noncomputable def repLCountTotal (T : ℕ) : ℕ :=
  Set.ncard {r : ℤ | r ∈ repIntL (0, 0) ∧ r ≤ (T : ℤ)}

/-- Defining formula for `repLCountTotal`. -/
theorem repLCountTotal_def :
    repLCountTotal = fun T : ℕ ↦ Set.ncard {r : ℤ | r ∈ repIntL (0, 0) ∧ r ≤ (T : ℤ)} := by
  rfl

/-- Evaluation formula for `repLCountTotal`. -/
theorem repLCountTotal_apply (T : ℕ) :
    repLCountTotal T = Set.ncard {r : ℤ | r ∈ repIntL (0, 0) ∧ r ≤ (T : ℤ)} := by
  rfl

/-- Since all elements of `repIntL (0, 0)` are nonnegative, `repLCountTotal T` equals the
cardinality of `repIntL (0, 0) ∩ [0, T]`. -/
theorem repLCountTotal_eq_Icc (T : ℕ) :
    repLCountTotal T = Set.ncard {r : ℤ | r ∈ repIntL (0, 0) ∧ 0 ≤ r ∧ r ≤ (T : ℤ)} := by
  rw [repLCountTotal_apply]; congr 1; ext r
  simp only [Set.mem_ofPred_eq, repIntL_zero_eq, Set.mem_range]
  exact ⟨fun ⟨⟨k, hk⟩, hle⟩ ↦ ⟨⟨k, hk⟩, hk ▸ tri_nonneg k, hle⟩, fun ⟨hr, _, hle⟩ ↦ ⟨hr, hle⟩⟩

/-- The total count of represented integers at most `T` equals `numTriLe T`. -/
theorem repLCountTotal_eq_numTriLe (T : ℕ) : repLCountTotal T = numTriLe T := by
  rw [repLCountTotal_apply]
  have hset : {r : ℤ | r ∈ repIntL (0, 0) ∧ r ≤ (T : ℤ)} =
      tri '' ((Finset.range (numTriLe T) : Finset ℕ) : Set ℕ) := by
    ext r
    simp only [Set.mem_ofPred_eq, repIntL_zero_eq, Set.mem_range, Set.mem_image,
      Finset.mem_coe, Finset.mem_range, ← tri_le_iff_lt_numTriLe]
    exact ⟨fun ⟨⟨k, hk⟩, hle⟩ ↦ ⟨k, hk.symm ▸ hle, hk⟩, fun ⟨k, hle, hk⟩ ↦ ⟨⟨k, hk⟩, hk ▸ hle⟩⟩
  rw [hset, Set.ncard_image_of_injective _ tri_injective, Set.ncard_coe_finset, Finset.card_range]

/-- For every `T : ℕ`, `0 < repLCountTotal T`. -/
theorem repLCountTotal_pos (T : ℕ) : 0 < repLCountTotal T :=
  repLCountTotal_eq_numTriLe T ▸ numTriLe_pos T

/-- The residue-class counting function $N_L(l, p; T)$: the number of represented integers
`r ∈ repIntL (0, 0)` with `r ≤ T` and `r ≡ l [ZMOD p]`. -/
noncomputable def countLMod (l p T : ℕ) : ℕ :=
  Set.ncard {r : ℤ | r ∈ repIntL (0, 0) ∧ r ≤ (T : ℤ) ∧ r ≡ (l : ℤ) [ZMOD (p : ℤ)]}

/-- Defining formula for `countLMod`. -/
theorem countLMod_def :
    countLMod = fun l p T : ℕ ↦
      Set.ncard {r : ℤ | r ∈ repIntL (0, 0) ∧ r ≤ (T : ℤ) ∧ r ≡ (l : ℤ) [ZMOD (p : ℤ)]} := by
  rfl

/-- Evaluation formula for `countLMod`. -/
theorem countLMod_apply (l p T : ℕ) :
    countLMod l p T =
      Set.ncard {r : ℤ | r ∈ repIntL (0, 0) ∧ r ≤ (T : ℤ) ∧ r ≡ (l : ℤ) [ZMOD (p : ℤ)]} := by
  rfl

/-- Expressing `countLMod l p T` as a filtered `Finset.range` count over triangular indices. -/
theorem countLMod_eq_filter_range (l p T : ℕ) :
    countLMod l p T =
      ((Finset.range (numTriLe T)).filter (fun k ↦ tri k ≡ (l : ℤ) [ZMOD (p : ℤ)])).card := by
  rw [countLMod_apply]
  have hset : {r : ℤ | r ∈ repIntL (0, 0) ∧ r ≤ (T : ℤ) ∧ r ≡ (l : ℤ) [ZMOD (p : ℤ)]} =
      tri '' (((Finset.range (numTriLe T)).filter
        (fun k ↦ tri k ≡ (l : ℤ) [ZMOD (p : ℤ)]) : Finset ℕ) : Set ℕ) := by
    ext r
    simp only [Set.mem_ofPred_eq, repIntL_zero_eq, Set.mem_range, Set.mem_image,
      Finset.mem_coe, Finset.mem_filter, Finset.mem_range, ← tri_le_iff_lt_numTriLe]
    exact ⟨fun ⟨⟨k, hk⟩, hle, hm⟩ ↦ ⟨k, ⟨hk.symm ▸ hle, hk.symm ▸ hm⟩, hk⟩,
      fun ⟨k, ⟨hle, hm⟩, hk⟩ ↦ ⟨⟨k, hk⟩, hk ▸ hle, hk ▸ hm⟩⟩
  rw [hset, Set.ncard_image_of_injective _ tri_injective, Set.ncard_coe_finset]

/-- Expressing `countLMod l p T` via equality in `ZMod p`. -/
theorem countLMod_eq_filter_zmod (l p T : ℕ) :
    countLMod l p T =
      ((Finset.range (numTriLe T)).filter (fun k ↦ (tri k : ZMod p) = (l : ZMod p))).card := by
  rw [countLMod_eq_filter_range]; congr 1; ext k; simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ by
    simpa [Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff (tri k) (l : ℤ) p).symm

/-- The finite-horizon density ratio $N_L(l, p; T) / \#(\mathscr{R}_L(0, 0) \cap [0, T])$. -/
noncomputable def densityLRatio (l p T : ℕ) : ℝ :=
  (countLMod l p T : ℝ) / (repLCountTotal T : ℝ)

/-- Defining formula for `densityLRatio`. -/
theorem densityLRatio_def :
    densityLRatio = fun l p T : ℕ ↦ (countLMod l p T : ℝ) / (repLCountTotal T : ℝ) := by
  rfl

/-- Evaluation formula for `densityLRatio`. -/
@[simp]
theorem densityLRatio_apply (l p T : ℕ) :
    densityLRatio l p T = (countLMod l p T : ℝ) / (repLCountTotal T : ℝ) := by
  rfl

/-- The limit density $\mathrm{dens}_L(l, p)$ of integers represented by `orbitL (0, 0)` that
fall in residue class `l (mod p)`. -/
noncomputable def densityL (l p : ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (fun T : ℕ ↦ densityLRatio l p T)

/-- Defining formula for `densityL`. -/
theorem densityL_def :
    densityL = fun l p : ℕ ↦ Filter.limUnder Filter.atTop (fun T : ℕ ↦ densityLRatio l p T) := by
  rfl

/-- Evaluation formula for `densityL`. -/
@[simp]
theorem densityL_apply (l p : ℕ) :
    densityL l p = Filter.limUnder Filter.atTop (fun T : ℕ ↦ densityLRatio l p T) := by
  rfl

/-- If `densityLRatio l p T` tends to `c` as `T → ∞`, then `densityL l p = c`. -/
theorem densityL_eq_of_tendsto {l p : ℕ} {c : ℝ}
    (h : Filter.Tendsto (fun T : ℕ ↦ densityLRatio l p T) Filter.atTop (nhds c)) :
    densityL l p = c :=
  h.limUnder_eq

end CountingFunctions

section PeriodicCounting

private lemma card_filter_range_add (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) :
    ((Finset.range (a + b)).filter P).card =
      ((Finset.range a).filter P).card +
        ((Finset.range b).filter (fun k ↦ P (a + k))).card := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Finset.range_add_one, Finset.filter_insert, Finset.range_add_one,
      Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), ih]; omega
    · exact ih

private lemma card_filter_range_periodic {P : ℕ → Prop} [DecidablePred P] {d : ℕ}
    (hper : ∀ k, P (k + d) ↔ P k) (n : ℕ) :
    ((Finset.range n).filter P).card =
      (n / d) * ((Finset.range d).filter P).card + ((Finset.range (n % d)).filter P).card := by
  have hshift : ∀ q k : ℕ, P (q * d + k) ↔ P k := fun q ↦ by
    induction q with
    | zero => intro k; simp
    | succ q ih => intro k; rw [show (q + 1) * d + k = (q * d + k) + d by ring, hper, ih]
  have hmul : ∀ m : ℕ, ((Finset.range (m * d)).filter P).card =
      m * ((Finset.range d).filter P).card := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_mul, one_mul, card_filter_range_add, ih]
      have hfilt : (Finset.range d).filter (fun k ↦ P (m * d + k)) =
          (Finset.range d).filter P := by ext k; simp only [Finset.mem_filter, hshift]
      rw [hfilt]; ring
  conv_lhs => rw [← Nat.div_add_mod' n d]
  rw [card_filter_range_add, hmul]
  congr 2; ext k; simp only [Finset.mem_filter, hshift]

private lemma tendsto_densityLRatio_of_block_bounds {l p d c : ℕ} (hd : 0 < d)
    (hlo : ∀ T : ℕ, (numTriLe T / d) * c ≤ countLMod l p T)
    (hhi : ∀ T : ℕ, countLMod l p T ≤ (numTriLe T / d) * c + c) :
    Filter.Tendsto (fun T : ℕ ↦ densityLRatio l p T) Filter.atTop
      (nhds ((c : ℝ) / (d : ℝ))) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hinv : Filter.Tendsto (fun T : ℕ ↦ (c : ℝ) * ((numTriLe T : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_numTriLe_atTop).const_mul (c : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub hinv) (by simpa using tendsto_const_nhds.add hinv)
    (fun T ↦ ?_) (fun T ↦ ?_)
  · rw [densityLRatio_apply, repLCountTotal_eq_numTriLe]
    have hNpos : (0 : ℝ) < (numTriLe T : ℝ) := by exact_mod_cast numTriLe_pos T
    have hdivR : ((numTriLe T / d : ℕ) : ℝ) * (d : ℝ) + ((numTriLe T % d : ℕ) : ℝ) =
        (numTriLe T : ℝ) := by exact_mod_cast Nat.div_add_mod' (numTriLe T) d
    have hremR : ((numTriLe T % d : ℕ) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast le_of_lt (Nat.mod_lt _ hd)
    have hloR : ((numTriLe T / d : ℕ) : ℝ) * (c : ℝ) ≤ (countLMod l p T : ℝ) := by
      exact_mod_cast hlo T
    have hq : (c : ℝ) / (d : ℝ) * (numTriLe T : ℝ) - (c : ℝ) ≤
        ((numTriLe T / d : ℕ) : ℝ) * (c : ℝ) := by
      have h1 : (c : ℝ) * ((numTriLe T : ℝ) - ((numTriLe T % d : ℕ) : ℝ)) =
          ((numTriLe T / d : ℕ) : ℝ) * (c : ℝ) * (d : ℝ) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left hremR (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
      have hcd : (c : ℝ) / (d : ℝ) * (numTriLe T : ℝ) * (d : ℝ) =
          (c : ℝ) * (numTriLe T : ℝ) := by field_simp
      exact le_of_mul_le_mul_right (by linarith) hdR
    have hmul : ((c : ℝ) / (d : ℝ) - (c : ℝ) * ((numTriLe T : ℝ))⁻¹) * (numTriLe T : ℝ) =
        (c : ℝ) / (d : ℝ) * (numTriLe T : ℝ) - (c : ℝ) := by
      have hne : (numTriLe T : ℝ) ≠ 0 := ne_of_gt hNpos; field_simp
    exact (le_div_iff₀ hNpos).mpr (by linarith)
  · rw [densityLRatio_apply, repLCountTotal_eq_numTriLe]
    have hNpos : (0 : ℝ) < (numTriLe T : ℝ) := by exact_mod_cast numTriLe_pos T
    have hdivR : ((numTriLe T / d : ℕ) : ℝ) * (d : ℝ) ≤ (numTriLe T : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (numTriLe T) d
    have hhiR : (countLMod l p T : ℝ) ≤ ((numTriLe T / d : ℕ) : ℝ) * (c : ℝ) + (c : ℝ) := by
      exact_mod_cast hhi T
    have hq : ((numTriLe T / d : ℕ) : ℝ) * (c : ℝ) ≤ (c : ℝ) / (d : ℝ) * (numTriLe T : ℝ) := by
      have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      have h1 : ((numTriLe T / d : ℕ) : ℝ) * (c : ℝ) * (d : ℝ) ≤
          (c : ℝ) * (numTriLe T : ℝ) := by nlinarith
      have hcd : (c : ℝ) / (d : ℝ) * (numTriLe T : ℝ) * (d : ℝ) =
          (c : ℝ) * (numTriLe T : ℝ) := by field_simp
      exact le_of_mul_le_mul_right (by linarith) hdR
    have hmul : ((c : ℝ) / (d : ℝ) + (c : ℝ) * ((numTriLe T : ℝ))⁻¹) * (numTriLe T : ℝ) =
        (c : ℝ) / (d : ℝ) * (numTriLe T : ℝ) + (c : ℝ) := by
      have hne : (numTriLe T : ℝ) ≠ 0 := ne_of_gt hNpos; field_simp
    exact (div_le_iff₀ hNpos).mpr (by linarith)

end PeriodicCounting

section PrimeTwo

/-- Modulo `2`, `tri k` is periodic with period `4`. -/
theorem tri_add_four_modEq_two (k : ℕ) : tri (k + 4) ≡ tri k [ZMOD 2] := by
  have h1 := two_mul_tri (k + 4); have h2 := two_mul_tri k
  rw [Int.modEq_iff_dvd]
  exact ⟨-(2 * (k : ℤ) + 5), by push_cast at h1; linarith⟩

private lemma countLMod_two_decomp (l T : ℕ) :
    countLMod l 2 T =
      (numTriLe T / 4) *
        ((Finset.range 4).filter (fun k ↦ (tri k : ZMod 2) = (l : ZMod 2))).card +
      ((Finset.range (numTriLe T % 4)).filter
        (fun k ↦ (tri k : ZMod 2) = (l : ZMod 2))).card := by
  rw [countLMod_eq_filter_zmod]
  exact card_filter_range_periodic (d := 4)
    (fun k ↦ by rw [(ZMod.intCast_eq_intCast_iff _ _ 2).mpr (tri_add_four_modEq_two k)]) _

private lemma card_filter_range_two_small :
    (((Finset.range 1).filter (fun k ↦ (tri k : ZMod 2) = 0)).card = 1 ∧
      ((Finset.range 1).filter (fun k ↦ (tri k : ZMod 2) = 1)).card = 0) ∧
    (((Finset.range 2).filter (fun k ↦ (tri k : ZMod 2) = 0)).card = 1 ∧
      ((Finset.range 2).filter (fun k ↦ (tri k : ZMod 2) = 1)).card = 1) ∧
    (((Finset.range 3).filter (fun k ↦ (tri k : ZMod 2) = 0)).card = 1 ∧
      ((Finset.range 3).filter (fun k ↦ (tri k : ZMod 2) = 1)).card = 2) ∧
    (((Finset.range 4).filter (fun k ↦ (tri k : ZMod 2) = 0)).card = 2 ∧
      ((Finset.range 4).filter (fun k ↦ (tri k : ZMod 2) = 1)).card = 2) := by
  have h0 : (tri 0 : ZMod 2) = 0 := by rw [tri_zero]; rfl
  have h1 : (tri 1 : ZMod 2) = 1 := by rw [tri_one]; rfl
  have h2 : (tri 2 : ZMod 2) = 1 := by rw [tri_two]; decide
  have h3 : (tri 3 : ZMod 2) = 0 := by
    have : tri 3 = 6 := by have := two_mul_tri 3; norm_num at this; linarith
    rw [this]; decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hstep : ∀ (n : ℕ) (a : ZMod 2),
      ((Finset.range (n + 1)).filter (fun k ↦ (tri k : ZMod 2) = a)).card =
        ((Finset.range n).filter (fun k ↦ (tri k : ZMod 2) = a)).card +
          if (tri n : ZMod 2) = a then 1 else 0 := fun n a ↦ by
    rw [Finset.range_add_one, Finset.filter_insert]; split_ifs <;> simp
  have c10 : ((Finset.range 1).filter (fun k ↦ (tri k : ZMod 2) = 0)).card = 1 := by
    rw [hstep 0 0, h0]; simp
  have c11 : ((Finset.range 1).filter (fun k ↦ (tri k : ZMod 2) = 1)).card = 0 := by
    rw [hstep 0 1, h0]; simp [h01]
  have c20 : ((Finset.range 2).filter (fun k ↦ (tri k : ZMod 2) = 0)).card = 1 := by
    rw [hstep 1 0, c10, h1]; simp [h10]
  have c21 : ((Finset.range 2).filter (fun k ↦ (tri k : ZMod 2) = 1)).card = 1 := by
    rw [hstep 1 1, c11, h1]; simp
  have c30 : ((Finset.range 3).filter (fun k ↦ (tri k : ZMod 2) = 0)).card = 1 := by
    rw [hstep 2 0, c20, h2]; simp [h10]
  have c31 : ((Finset.range 3).filter (fun k ↦ (tri k : ZMod 2) = 1)).card = 2 := by
    rw [hstep 2 1, c21, h2]; simp
  have c40 : ((Finset.range 4).filter (fun k ↦ (tri k : ZMod 2) = 0)).card = 2 := by
    rw [hstep 3 0, c30, h3]; simp
  have c41 : ((Finset.range 4).filter (fun k ↦ (tri k : ZMod 2) = 1)).card = 2 := by
    rw [hstep 3 1, c31, h3]; simp [h01]
  exact ⟨⟨c10, c11⟩, ⟨c20, c21⟩, ⟨c30, c31⟩, ⟨c40, c41⟩⟩

/-- Exact discrepancy bound modulo `2`: `|N_L(0, 2; T) - N_L(1, 2; T)| ≤ 1` for every `T : ℕ`. -/
theorem countLMod_two_discrepancy (T : ℕ) :
    |(countLMod 0 2 T : ℤ) - (countLMod 1 2 T : ℤ)| ≤ 1 := by
  have hc := card_filter_range_two_small
  rw [countLMod_two_decomp 0 T, countLMod_two_decomp 1 T]
  simp only [Nat.cast_zero, Nat.cast_one, hc.2.2.2.1, hc.2.2.2.2]
  have hr : numTriLe T % 4 < 4 := Nat.mod_lt _ (by decide)
  set r := numTriLe T % 4
  interval_cases r
  · simp
  · rw [hc.1.1, hc.1.2, abs_le]; push_cast; constructor <;> omega
  · rw [hc.2.1.1, hc.2.1.2, abs_le]; push_cast; constructor <;> omega
  · rw [hc.2.2.1.1, hc.2.2.1.2, abs_le]; push_cast; constructor <;> omega

/-- Limit form for `p = 2`: both residue classes `0` and `1` have limit density `1 / 2`. -/
theorem theoremLmodp_two_tendsto :
    Filter.Tendsto (fun T : ℕ ↦ densityLRatio 0 2 T) Filter.atTop (nhds (1 / 2 : ℝ)) ∧
      Filter.Tendsto (fun T : ℕ ↦ densityLRatio 1 2 T) Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have hc := card_filter_range_two_small.2.2.2
  have hhalf : ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = (1 / 2 : ℝ) := by norm_num
  refine ⟨?_, ?_⟩
  · rw [← hhalf]
    refine tendsto_densityLRatio_of_block_bounds (d := 4) (c := 2) (by decide) (fun T ↦ ?_)
      (fun T ↦ ?_)
    · rw [countLMod_two_decomp 0 T]; simp only [Nat.cast_zero, hc.1]; exact Nat.le_add_right _ _
    · rw [countLMod_two_decomp 0 T]; simp only [Nat.cast_zero, hc.1]
      have hsub := Finset.filter_subset_filter (fun k ↦ (tri k : ZMod 2) = 0)
        (Finset.range_mono (le_of_lt (Nat.mod_lt (numTriLe T) (by decide : 0 < 4))))
      have hle := (Finset.card_le_card hsub).trans_eq hc.1; omega
  · rw [← hhalf]
    refine tendsto_densityLRatio_of_block_bounds (d := 4) (c := 2) (by decide) (fun T ↦ ?_)
      (fun T ↦ ?_)
    · rw [countLMod_two_decomp 1 T]; simp only [Nat.cast_one, hc.2]; exact Nat.le_add_right _ _
    · rw [countLMod_two_decomp 1 T]; simp only [Nat.cast_one, hc.2]
      have hsub := Finset.filter_subset_filter (fun k ↦ (tri k : ZMod 2) = 1)
        (Finset.range_mono (le_of_lt (Nat.mod_lt (numTriLe T) (by decide : 0 < 4))))
      have hle := (Finset.card_le_card hsub).trans_eq hc.2; omega

/-- Limit densities modulo `2`: `densityL 0 2 = 1 / 2` and `densityL 1 2 = 1 / 2`. -/
theorem theoremLmodp_two : densityL 0 2 = 1 / 2 ∧ densityL 1 2 = 1 / 2 :=
  ⟨densityL_eq_of_tendsto theoremLmodp_two_tendsto.1,
    densityL_eq_of_tendsto theoremLmodp_two_tendsto.2⟩

end PrimeTwo

section OddPrimes

/-- The completed-square discriminant $2l + 2^{-2} \in \mathbb{Z}/p\mathbb{Z}$. -/
def discMod (p l : ℕ) : ZMod p :=
  2 * (l : ZMod p) + ((2 : ZMod p) ^ 2)⁻¹

/-- Defining formula for `discMod`. -/
theorem discMod_def :
    discMod = fun p l : ℕ ↦ (2 * (l : ZMod p) + ((2 : ZMod p) ^ 2)⁻¹ : ZMod p) := by
  rfl

/-- Evaluation formula for `discMod`. -/
@[simp, grind =]
theorem discMod_apply (p l : ℕ) :
    discMod p l = 2 * (l : ZMod p) + ((2 : ZMod p) ^ 2)⁻¹ := by
  rfl

private lemma two_ne_zero_zmod (p : ℕ) [hp' : Fact p.Prime] (hp : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := fun h ↦
  hp ((Nat.prime_dvd_prime_iff_eq hp'.out Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)))

private lemma four_mul_discMod (p l : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (4 : ZMod p) * discMod p l = ((8 * (l : ℤ) + 1 : ℤ) : ZMod p) := by
  have h4 : (2 : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 (two_ne_zero_zmod p hp)
  rw [discMod_apply, mul_add, show (4 : ZMod p) = (2 : ZMod p) ^ 2 by norm_num, mul_inv_cancel₀ h4]
  push_cast; ring

/-- Completing the square for triangular numbers modulo an odd prime `p`: `tri k ≡ l (mod p)` if
and only if `(k + 2⁻¹)^2 = 2l + 2⁻²` in `ZMod p`. -/
theorem tri_zmod_eq_iff (p l k : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (tri k : ZMod p) = (l : ZMod p) ↔
      ((k : ZMod p) + (2 : ZMod p)⁻¹) ^ 2 = discMod p l := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp
  have htri : (2 : ZMod p) * (tri k : ZMod p) = (k : ZMod p) * ((k : ZMod p) + 1) := by
    simpa using congrArg (Int.cast (R := ZMod p)) (two_mul_tri k)
  have hsq : ((k : ZMod p) + (2 : ZMod p)⁻¹) ^ 2 =
      (k : ZMod p) * ((k : ZMod p) + 1) + ((2 : ZMod p) ^ 2)⁻¹ := by
    calc ((k : ZMod p) + (2 : ZMod p)⁻¹) ^ 2
        = (k : ZMod p) ^ 2 + (k : ZMod p) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) +
            ((2 : ZMod p)⁻¹) ^ 2 := by ring
      _ = (k : ZMod p) ^ 2 + (k : ZMod p) * 1 + ((2 : ZMod p) ^ 2)⁻¹ := by
          rw [mul_inv_cancel₀ h2, inv_pow]
      _ = (k : ZMod p) * ((k : ZMod p) + 1) + ((2 : ZMod p) ^ 2)⁻¹ := by ring
  rw [hsq, discMod_apply, ← htri]
  exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ h2 (add_right_cancel h)⟩

/-- Equivalent integer-discriminant form: `(tri k : ZMod p) = l ↔ (2k + 1)^2 = 8l + 1`. -/
theorem tri_zmod_eq_iff_eight (p l k : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (tri k : ZMod p) = (l : ZMod p) ↔
      (2 * (k : ZMod p) + 1) ^ 2 = ((8 * (l : ℤ) + 1 : ℤ) : ZMod p) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = (2 : ZMod p) ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  rw [tri_zmod_eq_iff p l k hp, ← four_mul_discMod p l hp]
  have hlhs : (2 * (k : ZMod p) + 1) ^ 2 =
      (4 : ZMod p) * ((k : ZMod p) + (2 : ZMod p)⁻¹) ^ 2 := by
    calc (2 * (k : ZMod p) + 1) ^ 2
        = (2 * ((k : ZMod p) + (2 : ZMod p)⁻¹)) ^ 2 := by rw [mul_add, mul_inv_cancel₀ h2]
      _ = (4 : ZMod p) * ((k : ZMod p) + (2 : ZMod p)⁻¹) ^ 2 := by ring
  rw [hlhs]
  exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ h4 h⟩

/-- The Legendre symbol of `2l + 2⁻² (mod p)` equals `legendreSym p (8 * l + 1)`. -/
theorem legendreSym_discMod_eq (p l : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p ((discMod p l).val : ℤ) = legendreSym p (8 * (l : ℤ) + 1) := by
  have h2 : ((2 : ℤ) : ZMod p) ≠ 0 := by simpa using two_ne_zero_zmod p hp
  have hmul : (((2 : ℤ) ^ 2 * ((discMod p l).val : ℤ) : ℤ) : ZMod p) =
      ((8 * (l : ℤ) + 1 : ℤ) : ZMod p) := by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, ZMod.natCast_zmod_val,
      show (2 : ZMod p) ^ 2 = (4 : ZMod p) by norm_num, four_mul_discMod p l hp]
  have heq : legendreSym p ((2 : ℤ) ^ 2 * ((discMod p l).val : ℤ)) =
      legendreSym p (8 * (l : ℤ) + 1) := by simp only [legendreSym, hmul]
  rw [legendreSym.mul, legendreSym.sq_one' p h2, one_mul] at heq
  exact heq

/-- `discMod p l = 0` holds if and only if `(l : ZMod p) = -((2 : ZMod p) ^ 3)⁻¹`. -/
theorem discMod_eq_zero_iff (p l : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    discMod p l = 0 ↔ (l : ZMod p) = -((2 : ZMod p) ^ 3)⁻¹ := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp
  have h8 : (2 : ZMod p) ^ 3 ≠ 0 := pow_ne_zero 3 h2
  have h4 : (2 : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 h2
  rw [discMod_apply]
  constructor
  · intro h
    have hm := congrArg ((2 : ZMod p) ^ 2 * ·) h
    simp only [mul_add, mul_zero, mul_inv_cancel₀ h4] at hm
    have h2' : (2 : ZMod p) ^ 3 * (l : ZMod p) = -1 := by linear_combination hm
    calc (l : ZMod p) = ((2 : ZMod p) ^ 3)⁻¹ * ((2 : ZMod p) ^ 3 * (l : ZMod p)) := by
          rw [← mul_assoc, inv_mul_cancel₀ h8, one_mul]
      _ = -((2 : ZMod p) ^ 3)⁻¹ := by rw [h2']; ring
  · intro h; rw [h, show (2 : ZMod p) ^ 3 = (2 : ZMod p) * (2 : ZMod p) ^ 2 by ring,
      mul_inv_rev, mul_neg, ← mul_assoc, mul_comm (2 : ZMod p) ((2 : ZMod p) ^ 2)⁻¹,
      mul_assoc, mul_inv_cancel₀ h2, mul_one, neg_add_cancel]

/-- The Legendre symbol of `discMod p l` vanishes if and only if `l ≡ -2⁻³ (mod p)`. -/
theorem legendreSym_discMod_eq_zero_iff (p l : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p ((discMod p l).val : ℤ) = 0 ↔ (l : ZMod p) = -((2 : ZMod p) ^ 3)⁻¹ := by
  rw [legendreSym.eq_zero_iff, Int.cast_natCast, ZMod.natCast_zmod_val,
    discMod_eq_zero_iff p l hp]

/-- For an odd prime `p`, `tri k (mod p)` is periodic with period `p`. -/
theorem tri_zmod_add_prime (p k : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (tri (k + p) : ZMod p) = (tri k : ZMod p) := by
  have h1 : (2 : ZMod p) * (tri (k + p) : ZMod p) =
      ((k + p : ℕ) : ZMod p) * (((k + p : ℕ) : ZMod p) + 1) := by
    simpa using congrArg (Int.cast (R := ZMod p)) (two_mul_tri (k + p))
  have h2' : (2 : ZMod p) * (tri k : ZMod p) = (k : ZMod p) * ((k : ZMod p) + 1) := by
    simpa using congrArg (Int.cast (R := ZMod p)) (two_mul_tri k)
  apply mul_left_cancel₀ (two_ne_zero_zmod p hp)
  rw [h1, h2']; simp

/-- Palindromic symmetry: for an odd prime `p` and `k < p`,
`(tri (p - 1 - k) : ZMod p) = (tri k : ZMod p)`. -/
theorem tri_zmod_sub_one (p k : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hk : k < p) :
    (tri (p - 1 - k) : ZMod p) = (tri k : ZMod p) := by
  have h1 : (2 : ZMod p) * (tri (p - 1 - k) : ZMod p) =
      ((p - 1 - k : ℕ) : ZMod p) * (((p - 1 - k : ℕ) : ZMod p) + 1) := by
    simpa using congrArg (Int.cast (R := ZMod p)) (two_mul_tri (p - 1 - k))
  have h2' : (2 : ZMod p) * (tri k : ZMod p) = (k : ZMod p) * ((k : ZMod p) + 1) := by
    simpa using congrArg (Int.cast (R := ZMod p)) (two_mul_tri k)
  have hsub : ((p - 1 - k : ℕ) : ZMod p) = -(1 : ZMod p) - (k : ZMod p) := by
    have hcast := congrArg (Nat.cast (R := ZMod p)) (show (p - 1 - k) + (k + 1) = p by omega)
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at hcast
    linear_combination hcast
  apply mul_left_cancel₀ (two_ne_zero_zmod p hp)
  rw [h1, h2', hsub]; ring

private lemma eq_of_dvd_of_lt_two_mul {p n : ℕ} (hpos : 0 < n) (hlt : n < 2 * p) (hdvd : p ∣ n) :
    n = p := by
  rcases hdvd with ⟨t, rfl⟩
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp at hpos
    · exact ht
  have ht2 : t < 2 := by
    by_contra hge
    have : 2 * p ≤ p * t := by nlinarith
    omega
  have : t = 1 := by omega
  subst this; ring

/-- For an odd prime `p` and `k₁, k₂ < p`, `(tri k₁ : ZMod p) = (tri k₂ : ZMod p)` holds if and
only if `k₁ = k₂` or `k₁ + k₂ = p - 1`. -/
theorem tri_zmod_eq_tri_zmod_iff_of_lt {p k₁ k₂ : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hk₁ : k₁ < p) (hk₂ : k₂ < p) :
    (tri k₁ : ZMod p) = (tri k₂ : ZMod p) ↔ k₁ = k₂ ∨ k₁ + k₂ = p - 1 := by
  constructor
  · intro heq
    have h1 : (2 : ZMod p) * (tri k₁ : ZMod p) = (k₁ : ZMod p) * ((k₁ : ZMod p) + 1) := by
      simpa using congrArg (Int.cast (R := ZMod p)) (two_mul_tri k₁)
    have h2' : (2 : ZMod p) * (tri k₂ : ZMod p) = (k₂ : ZMod p) * ((k₂ : ZMod p) + 1) := by
      simpa using congrArg (Int.cast (R := ZMod p)) (two_mul_tri k₂)
    have hfac : ((k₁ : ZMod p) - (k₂ : ZMod p)) * ((k₁ : ZMod p) + (k₂ : ZMod p) + 1) = 0 := by
      linear_combination h1.symm + congrArg ((2 : ZMod p) * ·) heq + h2'
    rcases mul_eq_zero.mp hfac with hsub | hsum
    · left
      have hv := congrArg ZMod.val (sub_eq_zero.mp hsub)
      rwa [ZMod.val_natCast_of_lt hk₁, ZMod.val_natCast_of_lt hk₂] at hv
    · right
      have hdvd : p ∣ k₁ + k₂ + 1 := (ZMod.natCast_eq_zero_iff (k₁ + k₂ + 1) p).mp
        (by simpa [Nat.cast_add, Nat.cast_one] using hsum)
      have heqp := eq_of_dvd_of_lt_two_mul (by omega) (by omega) hdvd
      omega
  · rintro (rfl | hsum)
    · rfl
    · rw [show k₂ = p - 1 - k₁ by omega, tri_zmod_sub_one p k₁ hp hk₁]

private lemma odd_prime_two_mul_half {p : ℕ} [hp' : Fact p.Prime] (hp : p ≠ 2) :
    2 * ((p - 1) / 2) + 1 = p := by
  rcases hp'.out.odd_of_ne_two hp with ⟨m, rfl⟩; omega

private lemma countLMod_odd_decomp (p l T : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    countLMod l p T =
      (numTriLe T / p) *
        ((Finset.range p).filter (fun k ↦ (tri k : ZMod p) = (l : ZMod p))).card +
      ((Finset.range (numTriLe T % p)).filter
        (fun k ↦ (tri k : ZMod p) = (l : ZMod p))).card := by
  rw [countLMod_eq_filter_zmod]
  exact card_filter_range_periodic (d := p) (fun k ↦ by rw [tri_zmod_add_prime p k hp]) _

private lemma filter_range_odd_nonresidue {p l r : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hleg : legendreSym p ((discMod p l).val : ℤ) = -1) :
    ((Finset.range r).filter (fun k ↦ (tri k : ZMod p) = (l : ZMod p))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ htri
  rw [tri_zmod_eq_iff p l k hp] at htri
  have hnsq : ¬ IsSquare (discMod p l) := by
    rwa [legendreSym.eq_neg_one_iff, Int.cast_natCast, ZMod.natCast_zmod_val] at hleg
  exact hnsq ⟨(k : ZMod p) + (2 : ZMod p)⁻¹, by rw [← sq, htri]⟩

private lemma filter_range_odd_apex {p l r : ℕ} [hp' : Fact p.Prime] (hp : p ≠ 2)
    (hapex : (l : ZMod p) = -((2 : ZMod p) ^ 3)⁻¹) (hr : r ≤ p) :
    ((Finset.range r).filter (fun k ↦ (tri k : ZMod p) = (l : ZMod p))).card =
      if (p - 1) / 2 < r then 1 else 0 := by
  set m := (p - 1) / 2
  have hm_eq : 2 * m + 1 = p := odd_prime_two_mul_half hp
  have hdisc0 : discMod p l = 0 := (discMod_eq_zero_iff p l hp).mpr hapex
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp
  have hroot : ∀ k < p, (tri k : ZMod p) = (l : ZMod p) ↔ k = m := fun k hk ↦ by
    rw [tri_zmod_eq_iff p l k hp, hdisc0, sq_eq_zero_iff]
    constructor
    · intro h
      have hm := congrArg ((2 : ZMod p) * ·) h
      rw [mul_add, mul_inv_cancel₀ h2, mul_zero] at hm
      have hdvd : p ∣ 2 * k + 1 := (ZMod.natCast_eq_zero_iff (2 * k + 1) p).mp
        (by simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hm)
      have heqp := eq_of_dvd_of_lt_two_mul (by omega) (by omega) hdvd
      omega
    · rintro rfl
      have hmul : (2 : ZMod p) * ((m : ZMod p) + (2 : ZMod p)⁻¹) = 0 := by
        rw [mul_add, mul_inv_cancel₀ h2]
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
          (show ((2 * m + 1 : ℕ) : ZMod p) = 0 by rw [hm_eq, ZMod.natCast_self])
      exact (mul_eq_zero.mp hmul).resolve_left h2
  split_ifs with hmr
  · have hset : (Finset.range r).filter (fun k ↦ (tri k : ZMod p) = (l : ZMod p)) = {m} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun ⟨hkr, htri⟩ ↦ (hroot k (lt_of_lt_of_le hkr hr)).mp htri,
        fun hkm ↦ hkm ▸ ⟨hmr, (hroot m (by omega)).mpr rfl⟩⟩
    rw [hset, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hkr htri
    have hkr' : k < r := Finset.mem_range.mp hkr
    have hkm : k = m := (hroot k (lt_of_lt_of_le hkr' hr)).mp htri
    omega

private lemma exists_qr_roots {p l : ℕ} [hp' : Fact p.Prime] (hp : p ≠ 2)
    (hleg : legendreSym p ((discMod p l).val : ℤ) = 1) :
    ∃ k₁ k₂ : ℕ, k₁ < (p - 1) / 2 ∧ (p - 1) / 2 < k₂ ∧ k₂ < p ∧ k₁ + k₂ = p - 1 ∧
      (∀ k < p, (tri k : ZMod p) = (l : ZMod p) ↔ k = k₁ ∨ k = k₂) := by
  set m := (p - 1) / 2
  have hm_eq : 2 * m + 1 = p := odd_prime_two_mul_half hp
  have hdisc_ne : discMod p l ≠ 0 := fun h0 ↦ by
    have hz : legendreSym p ((discMod p l).val : ℤ) = 0 := by
      rw [legendreSym.eq_zero_iff, Int.cast_natCast, ZMod.natCast_zmod_val]; exact h0
    omega
  have hsq : IsSquare (discMod p l) := by
    have hne' : (((discMod p l).val : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact hdisc_ne
    have h := (legendreSym.eq_one_iff p hne').mp hleg
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rcases hsq with ⟨y, hy⟩
  let x : ZMod p := y - (2 : ZMod p)⁻¹
  let a : ℕ := x.val
  have ha_lt : a < p := x.val_lt
  have ha_sol : (tri a : ZMod p) = (l : ZMod p) := by
    rw [tri_zmod_eq_iff p l a hp, ZMod.natCast_zmod_val x,
      show x + (2 : ZMod p)⁻¹ = y from sub_add_cancel y _, sq, ← hy]
  have ha_ne_m : a ≠ m := fun ham ↦ by
    have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp
    have hm0 : (m : ZMod p) + (2 : ZMod p)⁻¹ = 0 := by
      have hmul : (2 : ZMod p) * ((m : ZMod p) + (2 : ZMod p)⁻¹) = 0 := by
        rw [mul_add, mul_inv_cancel₀ h2]
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
          (show ((2 * m + 1 : ℕ) : ZMod p) = 0 by rw [hm_eq, ZMod.natCast_self])
      exact (mul_eq_zero.mp hmul).resolve_left h2
    rw [tri_zmod_eq_iff p l a hp, ham, hm0, zero_pow (by decide : 2 ≠ 0)] at ha_sol
    exact hdisc_ne ha_sol.symm
  refine ⟨min a (p - 1 - a), max a (p - 1 - a), by omega, by omega, by omega, by omega, ?_⟩
  have hmin_sol : (tri (min a (p - 1 - a)) : ZMod p) = (l : ZMod p) := by
    rcases min_cases a (p - 1 - a) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rwa [hmin]
    · rw [hmin, tri_zmod_sub_one p a hp ha_lt, ha_sol]
  intro k hk
  rw [← hmin_sol, tri_zmod_eq_tri_zmod_iff_of_lt hp hk (by omega)]
  omega

private lemma filter_range_odd_qr_full {p l : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hleg : legendreSym p ((discMod p l).val : ℤ) = 1) :
    ((Finset.range p).filter (fun k ↦ (tri k : ZMod p) = (l : ZMod p))).card = 2 := by
  rcases exists_qr_roots hp hleg with ⟨k₁, k₂, hk₁, hk₂, hk₂p, _, hiff⟩
  have hset : (Finset.range p).filter (fun k ↦ (tri k : ZMod p) = (l : ZMod p)) = {k₁, k₂} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hkp, htri⟩ ↦ (hiff k hkp).mp htri, fun h ↦ h.elim
      (fun h1 ↦ h1 ▸ ⟨by omega, (hiff k₁ (by omega)).mpr (Or.inl rfl)⟩)
      (fun h2 ↦ h2 ▸ ⟨hk₂p, (hiff k₂ hk₂p).mpr (Or.inr rfl)⟩)⟩
  rw [hset, Finset.card_pair (by omega)]

private lemma filter_range_odd_qr_partial {p l r : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hleg : legendreSym p ((discMod p l).val : ℤ) = 1) (hr : r ≤ p) :
    (r ≤ (p - 1) / 2 →
      ((Finset.range r).filter (fun k ↦ (tri k : ZMod p) = (l : ZMod p))).card ≤ 1) ∧
    ((p - 1) / 2 < r →
      1 ≤ ((Finset.range r).filter (fun k ↦ (tri k : ZMod p) = (l : ZMod p))).card ∧
      ((Finset.range r).filter (fun k ↦ (tri k : ZMod p) = (l : ZMod p))).card ≤ 2) := by
  rcases exists_qr_roots hp hleg with ⟨k₁, k₂, hk₁, hk₂, hk₂p, _, hiff⟩
  constructor
  · intro hle
    have hsub1 : (Finset.range r).filter (fun k ↦ (tri k : ZMod p) = (l : ZMod p)) ⊆ {k₁} := by
      intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
      simp only [Finset.mem_singleton]
      rcases (hiff k (lt_of_lt_of_le hk.1 hr)).mp hk.2 with rfl | rfl
      · rfl
      · omega
    exact (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton k₁)
  · intro hgt
    have hsub2 : (Finset.range r).filter (fun k ↦ (tri k : ZMod p) = (l : ZMod p)) ⊆ {k₁, k₂} := by
      intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact (hiff k (lt_of_lt_of_le hk.1 hr)).mp hk.2
    have hmem : k₁ ∈ (Finset.range r).filter (fun k ↦ (tri k : ZMod p) = (l : ZMod p)) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (hiff k₁ (by omega)).mpr (Or.inl rfl)⟩
    exact ⟨Finset.card_pos.mpr ⟨k₁, hmem⟩,
      (Finset.card_le_card hsub2).trans_eq (Finset.card_pair (by omega))⟩

/-- Nonresidue vanishing: if `legendreSym p (2l + 2⁻²) = -1`, then `countLMod l p T = 0` for
every `T : ℕ`. -/
theorem countLMod_odd_nonresidue {p l : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hleg : legendreSym p ((discMod p l).val : ℤ) = -1) (T : ℕ) :
    countLMod l p T = 0 := by
  rw [countLMod_eq_filter_zmod]; exact filter_range_odd_nonresidue hp hleg

/-- Apex-versus-quadratic-residue discrepancy bound: if `l ≡ -2⁻³ (mod p)` and
`legendreSym p (2l₁ + 2⁻²) = 1`, then `|2 * N_L(l, p; T) - N_L(l₁, p; T)| ≤ 1` for all `T`. -/
theorem countLMod_odd_apex_sub_qr_discrepancy {p l l₁ : ℕ} [hp' : Fact p.Prime] (hp : p ≠ 2)
    (hapex : (l : ZMod p) = -((2 : ZMod p) ^ 3)⁻¹)
    (hleg : legendreSym p ((discMod p l₁).val : ℤ) = 1) (T : ℕ) :
    |2 * (countLMod l p T : ℤ) - (countLMod l₁ p T : ℤ)| ≤ 1 := by
  have hp_pos : 0 < p := hp'.out.pos
  have hr_le : numTriLe T % p ≤ p := le_of_lt (Nat.mod_lt _ hp_pos)
  rw [countLMod_odd_decomp p l T hp, countLMod_odd_decomp p l₁ T hp,
    filter_range_odd_apex hp hapex le_rfl, filter_range_odd_apex hp hapex hr_le,
    filter_range_odd_qr_full hp hleg,
    ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (p - 1) / 2 < p) h, mul_one]
  have hpart := filter_range_odd_qr_partial (r := numTriLe T % p) hp hleg hr_le
  by_cases hmr : (p - 1) / 2 < numTriLe T % p
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmr h, abs_le]; push_cast
    have ⟨h1, h2⟩ := hpart.2 hmr; constructor <;> omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmr, abs_le]; push_cast
    have h1 := hpart.1 (Nat.le_of_not_lt hmr); constructor <;> omega

/-- Pairwise quadratic-residue discrepancy bound: if `legendreSym p (2l₁ + 2⁻²) = 1` and
`legendreSym p (2l₂ + 2⁻²) = 1`, then `|N_L(l₁, p; T) - N_L(l₂, p; T)| ≤ 1` for all `T`. -/
theorem countLMod_odd_qr_discrepancy {p l₁ l₂ : ℕ} [hp' : Fact p.Prime] (hp : p ≠ 2)
    (hleg₁ : legendreSym p ((discMod p l₁).val : ℤ) = 1)
    (hleg₂ : legendreSym p ((discMod p l₂).val : ℤ) = 1) (T : ℕ) :
    |(countLMod l₁ p T : ℤ) - (countLMod l₂ p T : ℤ)| ≤ 1 := by
  have hr_le : numTriLe T % p ≤ p := le_of_lt (Nat.mod_lt _ hp'.out.pos)
  rw [countLMod_odd_decomp p l₁ T hp, countLMod_odd_decomp p l₂ T hp,
    filter_range_odd_qr_full hp hleg₁, filter_range_odd_qr_full hp hleg₂, abs_le]
  have hpart₁ := filter_range_odd_qr_partial (r := numTriLe T % p) hp hleg₁ hr_le
  have hpart₂ := filter_range_odd_qr_partial (r := numTriLe T % p) hp hleg₂ hr_le
  push_cast
  by_cases hmr : (p - 1) / 2 < numTriLe T % p
  · have ⟨h1a, h1b⟩ := hpart₁.2 hmr; have ⟨h2a, h2b⟩ := hpart₂.2 hmr; constructor <;> omega
  · have h1 := hpart₁.1 (Nat.le_of_not_lt hmr); have h2 := hpart₂.1 (Nat.le_of_not_lt hmr)
    constructor <;> omega

/-- Limit density ratio tends to `0` on quadratic-nonresidue classes modulo an odd prime `p`. -/
theorem theoremLmodp_odd_tendsto_nonresidue {p l : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hleg : legendreSym p ((discMod p l).val : ℤ) = -1) :
    Filter.Tendsto (fun T : ℕ ↦ densityLRatio l p T) Filter.atTop (nhds (0 : ℝ)) := by
  have heq : (fun T : ℕ ↦ densityLRatio l p T) = fun _ ↦ (0 : ℝ) := by
    ext T; rw [densityLRatio_apply, countLMod_odd_nonresidue (by omega) hleg T]; simp
  rw [heq]; exact tendsto_const_nhds

/-- Limit density ratio tends to `1 / p` on the apex class `l ≡ -2⁻³ (mod p)` for odd prime `p`.
-/
theorem theoremLmodp_odd_tendsto_apex {p l : ℕ} [hp' : Fact p.Prime] (hp : 3 ≤ p)
    (hapex : (l : ZMod p) = -((2 : ZMod p) ^ 3)⁻¹) :
    Filter.Tendsto (fun T : ℕ ↦ densityLRatio l p T) Filter.atTop (nhds (1 / (p : ℝ))) := by
  have hp2 : p ≠ 2 := by omega
  rw [show (1 : ℝ) / (p : ℝ) = ((1 : ℕ) : ℝ) / (p : ℝ) by norm_num]
  refine tendsto_densityLRatio_of_block_bounds (d := p) (c := 1) hp'.out.pos (fun T ↦ ?_)
    (fun T ↦ ?_)
  · rw [countLMod_odd_decomp p l T hp2, filter_range_odd_apex hp2 hapex le_rfl,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (p - 1) / 2 < p) h]
    exact Nat.le_add_right _ _
  · have hr_le : numTriLe T % p ≤ p := le_of_lt (Nat.mod_lt _ hp'.out.pos)
    rw [countLMod_odd_decomp p l T hp2, filter_range_odd_apex hp2 hapex le_rfl,
      filter_range_odd_apex hp2 hapex hr_le,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (p - 1) / 2 < p) h]
    split_ifs <;> omega

/-- Limit density ratio tends to `2 / p` on quadratic-residue classes modulo an odd prime `p`. -/
theorem theoremLmodp_odd_tendsto_qr {p l : ℕ} [hp' : Fact p.Prime] (hp : 3 ≤ p)
    (hleg : legendreSym p ((discMod p l).val : ℤ) = 1) :
    Filter.Tendsto (fun T : ℕ ↦ densityLRatio l p T) Filter.atTop (nhds (2 / (p : ℝ))) := by
  have hp2 : p ≠ 2 := by omega
  rw [show (2 : ℝ) / (p : ℝ) = ((2 : ℕ) : ℝ) / (p : ℝ) by norm_num]
  refine tendsto_densityLRatio_of_block_bounds (d := p) (c := 2) hp'.out.pos (fun T ↦ ?_)
    (fun T ↦ ?_)
  · rw [countLMod_odd_decomp p l T hp2, filter_range_odd_qr_full hp2 hleg]
    exact Nat.le_add_right _ _
  · have hr_le : numTriLe T % p ≤ p := le_of_lt (Nat.mod_lt _ hp'.out.pos)
    rw [countLMod_odd_decomp p l T hp2, filter_range_odd_qr_full hp2 hleg]
    have hpart := filter_range_odd_qr_partial (r := numTriLe T % p) hp2 hleg hr_le
    by_cases hmr : (p - 1) / 2 < numTriLe T % p
    · have ⟨_, h2b⟩ := hpart.2 hmr; omega
    · have h1 := hpart.1 (Nat.le_of_not_lt hmr); omega

/-- Combined limit form for every odd prime `p ≥ 3` and `l : ℕ`: `densityLRatio l p T` converges
to `0`, `1 / p`, or `2 / p` according to the Legendre symbol of `2l + 2⁻² (mod p)`. -/
theorem theoremLmodp_odd_tendsto {p l : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    (legendreSym p ((discMod p l).val : ℤ) = -1 →
      Filter.Tendsto (fun T : ℕ ↦ densityLRatio l p T) Filter.atTop (nhds (0 : ℝ))) ∧
    ((l : ZMod p) = -((2 : ZMod p) ^ 3)⁻¹ →
      Filter.Tendsto (fun T : ℕ ↦ densityLRatio l p T) Filter.atTop (nhds (1 / (p : ℝ)))) ∧
    (legendreSym p ((discMod p l).val : ℤ) = 1 →
      Filter.Tendsto (fun T : ℕ ↦ densityLRatio l p T) Filter.atTop (nhds (2 / (p : ℝ)))) :=
  ⟨theoremLmodp_odd_tendsto_nonresidue hp,
    theoremLmodp_odd_tendsto_apex hp,
    theoremLmodp_odd_tendsto_qr hp⟩

/-- Exact limit densities `densityL l p` for every odd prime `p ≥ 3`, taking values `0`, `1 / p`,
or `2 / p` according to the Legendre symbol of `2l + 2⁻² (mod p)`. -/
theorem theoremLmodp_odd {p l : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    (legendreSym p ((discMod p l).val : ℤ) = -1 → densityL l p = 0) ∧
    ((l : ZMod p) = -((2 : ZMod p) ^ 3)⁻¹ → densityL l p = 1 / (p : ℝ)) ∧
    (legendreSym p ((discMod p l).val : ℤ) = 1 → densityL l p = 2 / (p : ℝ)) :=
  ⟨fun h ↦ densityL_eq_of_tendsto (theoremLmodp_odd_tendsto_nonresidue hp h),
    fun h ↦ densityL_eq_of_tendsto (theoremLmodp_odd_tendsto_apex hp h),
    fun h ↦ densityL_eq_of_tendsto (theoremLmodp_odd_tendsto_qr hp h)⟩

end OddPrimes

section ConcreteExamples

private lemma apex_of_dvd {p l : ℕ} [Fact p.Prime] (hp : p ≠ 2) (h : p ∣ 8 * l + 1) :
    (l : ZMod p) = -((2 : ZMod p) ^ 3)⁻¹ := by
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = (2 : ZMod p) ^ 2 by norm_num]
    exact pow_ne_zero 2 (two_ne_zero_zmod p hp)
  have hz : ((8 * (l : ℤ) + 1 : ℤ) : ZMod p) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (8 * l + 1) p).mpr h
    simpa [Nat.cast_add, Nat.cast_mul] using this
  have hm := four_mul_discMod p l hp
  rw [hz] at hm
  exact (discMod_eq_zero_iff p l hp).mp ((mul_eq_zero.mp hm).resolve_left h4)

private lemma legendreSym_discMod_one_of_sq {p l k : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hk : ¬ p ∣ k) (hmod : (8 * l + 1) % p = (k * k) % p) :
    legendreSym p ((discMod p l).val : ℤ) = 1 := by
  rw [legendreSym_discMod_eq p l hp]
  have hax : ((8 * (l : ℤ) + 1 : ℤ) : ZMod p) = (k : ZMod p) * (k : ZMod p) := by
    have hnat : ((8 * l + 1 : ℕ) : ZMod p) = ((k * k : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' (8 * l + 1) (k * k) p).mpr hmod
    simpa [Nat.cast_add, Nat.cast_mul] using hnat
  have hx : (k : ZMod p) ≠ 0 := fun h ↦ hk ((ZMod.natCast_eq_zero_iff k p).mp h)
  exact (legendreSym.eq_one_iff p (by rw [hax]; exact mul_ne_zero hx hx)).mpr ⟨(k : ZMod p), hax⟩

private lemma legendreSym_discMod_neg_one_of_forall {p l : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (h : ∀ k < p, (8 * l + 1) % p ≠ (k * k) % p) :
    legendreSym p ((discMod p l).val : ℤ) = -1 := by
  rw [legendreSym_discMod_eq p l hp, legendreSym.eq_neg_one_iff]
  rintro ⟨x, hx⟩
  have hnat : ((8 * l + 1 : ℕ) : ZMod p) = ((x.val * x.val : ℕ) : ZMod p) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]; simpa [Nat.cast_add, Nat.cast_mul] using hx
  exact h x.val x.val_lt ((ZMod.natCast_eq_natCast_iff' (8 * l + 1) (x.val * x.val) p).mp hnat)

/-- Exact discrepancy estimates modulo `3`: `N_L(2, 3; T) = 0` and
`|N_L(0, 3; T) - 2 * N_L(1, 3; T)| ≤ 1` for every `T : ℕ`. -/
theorem countLMod_three_discrepancy (T : ℕ) :
    countLMod 2 3 T = 0 ∧ |(countLMod 0 3 T : ℤ) - 2 * (countLMod 1 3 T : ℤ)| ≤ 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h0 := legendreSym_discMod_one_of_sq (p := 3) (l := 0) (k := 1) (by decide) (by decide) rfl
  have h1 := apex_of_dvd (p := 3) (l := 1) (by decide) (by decide)
  have h2 := legendreSym_discMod_neg_one_of_forall (p := 3) (l := 2) (by decide) (by decide)
  refine ⟨countLMod_odd_nonresidue (by decide) h2 T, ?_⟩
  rw [abs_sub_comm]
  exact countLMod_odd_apex_sub_qr_discrepancy (by decide) h1 h0 T

/-- Exact limit densities modulo `3`: `dens_L(0, 3) = 2/3`, `dens_L(1, 3) = 1/3`, and
`dens_L(2, 3) = 0`. -/
theorem densityL_three :
    densityL 0 3 = 2 / 3 ∧ densityL 1 3 = 1 / 3 ∧ densityL 2 3 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h0 := legendreSym_discMod_one_of_sq (p := 3) (l := 0) (k := 1) (by decide) (by decide) rfl
  have h1 := apex_of_dvd (p := 3) (l := 1) (by decide) (by decide)
  have h2 := legendreSym_discMod_neg_one_of_forall (p := 3) (l := 2) (by decide) (by decide)
  exact ⟨by simpa using (theoremLmodp_odd (p := 3) (l := 0) (by decide)).2.2 h0,
    by simpa using (theoremLmodp_odd (p := 3) (l := 1) (by decide)).2.1 h1,
    (theoremLmodp_odd (p := 3) (l := 2) (by decide)).1 h2⟩

/-- Exact discrepancy estimates modulo `5`: `N_L(2, 5; T) = 0`, `N_L(4, 5; T) = 0`,
`|N_L(0, 5; T) - N_L(1, 5; T)| ≤ 1`, and `|N_L(0, 5; T) - 2 * N_L(3, 5; T)| ≤ 1` for every `T`.
-/
theorem countLMod_five_discrepancy (T : ℕ) :
    countLMod 2 5 T = 0 ∧ countLMod 4 5 T = 0 ∧
      |(countLMod 0 5 T : ℤ) - (countLMod 1 5 T : ℤ)| ≤ 1 ∧
      |(countLMod 0 5 T : ℤ) - 2 * (countLMod 3 5 T : ℤ)| ≤ 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h0 := legendreSym_discMod_one_of_sq (p := 5) (l := 0) (k := 1) (by decide) (by decide) rfl
  have h1 := legendreSym_discMod_one_of_sq (p := 5) (l := 1) (k := 3) (by decide) (by decide) rfl
  have h2 := legendreSym_discMod_neg_one_of_forall (p := 5) (l := 2) (by decide) (by decide)
  have h3 := apex_of_dvd (p := 5) (l := 3) (by decide) (by decide)
  have h4 := legendreSym_discMod_neg_one_of_forall (p := 5) (l := 4) (by decide) (by decide)
  refine ⟨countLMod_odd_nonresidue (by decide) h2 T, countLMod_odd_nonresidue (by decide) h4 T,
    countLMod_odd_qr_discrepancy (by decide) h0 h1 T, ?_⟩
  rw [abs_sub_comm]
  exact countLMod_odd_apex_sub_qr_discrepancy (by decide) h3 h0 T

/-- Exact limit densities modulo `5`: `dens_L(0, 5) = dens_L(1, 5) = 2/5`, `dens_L(3, 5) = 1/5`,
and `dens_L(2, 5) = dens_L(4, 5) = 0`. -/
theorem densityL_five :
    densityL 0 5 = 2 / 5 ∧ densityL 1 5 = 2 / 5 ∧ densityL 3 5 = 1 / 5 ∧
      densityL 2 5 = 0 ∧ densityL 4 5 = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h0 := legendreSym_discMod_one_of_sq (p := 5) (l := 0) (k := 1) (by decide) (by decide) rfl
  have h1 := legendreSym_discMod_one_of_sq (p := 5) (l := 1) (k := 3) (by decide) (by decide) rfl
  have h2 := legendreSym_discMod_neg_one_of_forall (p := 5) (l := 2) (by decide) (by decide)
  have h3 := apex_of_dvd (p := 5) (l := 3) (by decide) (by decide)
  have h4 := legendreSym_discMod_neg_one_of_forall (p := 5) (l := 4) (by decide) (by decide)
  exact ⟨by simpa using (theoremLmodp_odd (p := 5) (l := 0) (by decide)).2.2 h0,
    by simpa using (theoremLmodp_odd (p := 5) (l := 1) (by decide)).2.2 h1,
    by simpa using (theoremLmodp_odd (p := 5) (l := 3) (by decide)).2.1 h3,
    (theoremLmodp_odd (p := 5) (l := 2) (by decide)).1 h2,
    (theoremLmodp_odd (p := 5) (l := 4) (by decide)).1 h4⟩

/-- Exceptional median-density residue classes for `p ∈ {13, 17, 37, 101}`: `l = 8, 2, 23, 63`
satisfy `l ≡ -2⁻³ (mod p)` respectively. -/
theorem apex_examples :
    (8 : ZMod 13) = -((2 : ZMod 13) ^ 3)⁻¹ ∧
      (2 : ZMod 17) = -((2 : ZMod 17) ^ 3)⁻¹ ∧
      (23 : ZMod 37) = -((2 : ZMod 37) ^ 3)⁻¹ ∧
      (63 : ZMod 101) = -((2 : ZMod 101) ^ 3)⁻¹ := by
  have h13 : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h17 : Fact (Nat.Prime 17) := ⟨by decide⟩
  have h37 : Fact (Nat.Prime 37) := ⟨by decide⟩
  have h101 : Fact (Nat.Prime 101) := ⟨by decide⟩
  exact ⟨apex_of_dvd (p := 13) (l := 8) (by decide) (by decide),
    apex_of_dvd (p := 17) (l := 2) (by decide) (by decide),
    apex_of_dvd (p := 37) (l := 23) (by decide) (by decide),
    apex_of_dvd (p := 101) (l := 63) (by decide) (by decide)⟩

/-- Modulo `17`, the residue classes `l < 17` with nonzero limit density `densityL l 17 ≠ 0` are
precisely `{0, 1, 2, 3, 4, 6, 10, 11, 15}`, with `densityL 2 17 = 1 / 17` and
`densityL l 17 = 2 / 17` on the remaining eight classes. -/
theorem nonzero_density_mod_17 :
    (∀ l < 17, densityL l 17 ≠ 0 ↔ l ∈ ({0, 1, 2, 3, 4, 6, 10, 11, 15} : Finset ℕ)) ∧
      densityL 2 17 = 1 / 17 ∧
      ∀ l ∈ ({0, 1, 3, 4, 6, 10, 11, 15} : Finset ℕ), densityL l 17 = 2 / 17 := by
  have h17 : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hd2 : densityL 2 17 = 1 / 17 := by
    simpa using (theoremLmodp_odd (p := 17) (l := 2) (by decide)).2.1 apex_examples.2.1
  have hqr : ∀ l ∈ ({0, 1, 3, 4, 6, 10, 11, 15} : Finset ℕ), densityL l 17 = 2 / 17 := by
    intro l hl
    have hleg : legendreSym 17 ((discMod 17 l).val : ℤ) = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact legendreSym_discMod_one_of_sq (p := 17) (l := 0) (k := 1) (by decide) (by decide) rfl
      · exact legendreSym_discMod_one_of_sq (p := 17) (l := 1) (k := 3) (by decide) (by decide) rfl
      · exact legendreSym_discMod_one_of_sq (p := 17) (l := 3) (k := 5) (by decide) (by decide) rfl
      · exact legendreSym_discMod_one_of_sq (p := 17) (l := 4) (k := 4) (by decide) (by decide) rfl
      · exact legendreSym_discMod_one_of_sq (p := 17) (l := 6) (k := 7) (by decide) (by decide) rfl
      · exact legendreSym_discMod_one_of_sq (p := 17) (l := 10) (k := 9) (by decide) (by decide) rfl
      · exact legendreSym_discMod_one_of_sq (p := 17) (l := 11) (k := 2) (by decide) (by decide) rfl
      · exact legendreSym_discMod_one_of_sq (p := 17) (l := 15) (k := 6) (by decide) (by decide) rfl
    simpa using (theoremLmodp_odd (p := 17) (l := l) (by decide)).2.2 hleg
  have hnqr : ∀ l ∈ ({5, 7, 8, 9, 12, 13, 14, 16} : Finset ℕ), densityL l 17 = 0 := by
    intro l hl
    have hleg : legendreSym 17 ((discMod 17 l).val : ℤ) = -1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact legendreSym_discMod_neg_one_of_forall (p := 17) (l := 5) (by decide) (by decide)
      · exact legendreSym_discMod_neg_one_of_forall (p := 17) (l := 7) (by decide) (by decide)
      · exact legendreSym_discMod_neg_one_of_forall (p := 17) (l := 8) (by decide) (by decide)
      · exact legendreSym_discMod_neg_one_of_forall (p := 17) (l := 9) (by decide) (by decide)
      · exact legendreSym_discMod_neg_one_of_forall (p := 17) (l := 12) (by decide) (by decide)
      · exact legendreSym_discMod_neg_one_of_forall (p := 17) (l := 13) (by decide) (by decide)
      · exact legendreSym_discMod_neg_one_of_forall (p := 17) (l := 14) (by decide) (by decide)
      · exact legendreSym_discMod_neg_one_of_forall (p := 17) (l := 16) (by decide) (by decide)
    exact (theoremLmodp_odd (p := 17) (l := l) (by decide)).1 hleg
  refine ⟨fun l hl ↦ ?_, hd2, hqr⟩
  interval_cases l
  · rw [hqr 0 (by decide)]; norm_num
  · rw [hqr 1 (by decide)]; norm_num
  · rw [hd2]; norm_num
  · rw [hqr 3 (by decide)]; norm_num
  · rw [hqr 4 (by decide)]; norm_num
  · rw [hnqr 5 (by decide)]; simp
  · rw [hqr 6 (by decide)]; norm_num
  · rw [hnqr 7 (by decide)]; simp
  · rw [hnqr 8 (by decide)]; simp
  · rw [hnqr 9 (by decide)]; simp
  · rw [hqr 10 (by decide)]; norm_num
  · rw [hqr 11 (by decide)]; norm_num
  · rw [hnqr 12 (by decide)]; simp
  · rw [hnqr 13 (by decide)]; simp
  · rw [hnqr 14 (by decide)]; simp
  · rw [hqr 15 (by decide)]; norm_num
  · rw [hnqr 16 (by decide)]; simp

end ConcreteExamples

end Papers.arxiv_2403_14894

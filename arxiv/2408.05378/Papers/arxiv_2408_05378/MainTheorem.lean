module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgis Kemeklis, "Fertility Numbers of
   Consecutive $S_3$ Pattern-Avoiding Stack-Sorting maps", arXiv:2408.05378 (v1),
   https://arxiv.org/abs/2408.05378v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05378.HookPatterns
public import Papers.arxiv_2408_05378.MonotonePatterns
public import Papers.arxiv_2408_05378.ValleyPeakPatterns

/-!
# Main Theorem (Theorem 1.1), Summary Chart, and Conjecture 4.1 (`arXiv:2408.05378v1`, Sections 1–4)

Assembles the main theorem of Jurgis Kemeklis, *Fertility Numbers of Consecutive $S_3$
Pattern-Avoiding Stack-Sorting maps* (`arXiv:2408.05378v1`), the complete six-row Section 3
summary chart, and the Section 4 future-directions analysis of Conjecture 4.1:
- **Theorem 1.1 (`\label{first+}`, `introduction.tex:13-15` & `proofs.tex:219`)**:
  every positive integer $f \ge 1$ is a fertility number for every consecutive-pattern-avoiding
  stack-sorting map $\mathrm{SC}_\sigma$ with $\sigma \in S_3$ (`first_plus_all_pos_fertility_S3`
  and `first_plus_patternPerm`).
- **Section 3 Summary Chart (`proofs.tex:3-22`)**:
  simultaneous verification of all six rows (`123`, `321`, `312`, `132`, `213`, `231`) in
  `section3_summary_chart`.
- **Section 4 Conjecture 4.1 (`future_directions.tex:3-5`)**:
  length-`n` fertility set `fertilitySet σ n` (`fertilityFinset σ n`), equivalence of
  `PatternPerm.KemeklisFertilityConjecture` with interval inclusion
  `Set.Icc 1 (2 ^ (n - 3)) ⊆ fertilitySet σ n` (`kemeklisFertilityConjecture_iff_subset`),
  complement reduction to `perm213` (`kemeklisFertilityConjecture_iff_perm213`), unconditional
  verification of both `⊆` and strict `⊂` for $n \in \{3, 4, 5\}$
  (`conjecture4_1_verified_up_to_five`, `conjecture4_1_ssubset_up_to_five`), and sharpness of the
  upper endpoint $2^{n-3}$ at $n = 4$ (`conjecture4_1_upper_bound_sharp_fin4`).

## Main declarations

- `first_plus_all_pos_fertility_S3`, `first_plus_patternPerm`, `section3_summary_chart`.
- `fertilitySet`, `fertilityFinset`, `coe_fertilityFinset`, `fertilitySet_complement`.
- `kemeklisFertilityConjecture_iff_subset`, `kemeklisFertilityConjecture_iff_perm213`,
  `conjecture4_1_interval_subset`.
- `conjecture4_1_verified_up_to_five`, `conjecture4_1_ssubset_up_to_five`,
  `conjecture4_1_upper_bound_sharp_fin4`.

## Source correspondence

Corresponds to `introduction.tex`,
`proofs.tex` (lines 3–22 and 219), and
`future_directions.tex` (lines 3–5) in `arXiv:2408.05378v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_05378

/-! ### 1. Main Theorem 1.1 and Section 3 Summary Chart -/

/-- **Theorem 1.1** (`introduction.tex:13-15`, proved at `proofs.tex:219`):
for every positive integer $f \ge 1$ and every pattern $\sigma \in S_3$
(`σ ∈ PatternPerm.permsOfSize 3`), $f$ is a fertility number for $\mathrm{SC}_\sigma$. -/
theorem first_plus_all_pos_fertility_S3 (f : ℕ) (hf : 1 ≤ f) (σ : PatternPerm)
    (hσ : σ ∈ PatternPerm.permsOfSize 3) :
    IsFertilityNumber σ f := by
  have hsz : σ.size = 3 := PatternPerm.mem_permsOfSize.mp hσ
  rcases PatternPerm.eq_of_size_eq_three hsz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact isFertilityNumber_perm123 hf
  · exact isFertilityNumber_perm132 hf
  · exact isFertilityNumber_perm213 hf
  · exact isFertilityNumber_perm231 hf
  · exact isFertilityNumber_perm312 hf
  · exact isFertilityNumber_perm321 hf

/-- `PatternPerm`-carrier formulation of **Theorem 1.1**: for every $f \ge 1$
and every $\sigma \in \mathrm{permsOfSize}\,3$, there exists a nonempty pattern permutation $\pi$
whose `{σ}`-consecutive stack-sorting fertility equals $f$. -/
theorem first_plus_patternPerm (f : ℕ) (hf : 1 ≤ f) (σ : PatternPerm)
    (hσ : σ ∈ PatternPerm.permsOfSize 3) :
    ∃ π : PatternPerm, π.perm.consecutiveFertility {σ} = f :=
  (isFertilityNumber_iff_exists_patternPerm σ f).mp (first_plus_all_pos_fertility_S3 f hf σ hσ)

/-- **Section 3 Summary Chart** (`proofs.tex:3-22`): simultaneous verification of all six rows of
Kemeklis's summary table across $\sigma \in \{123, 321, 312, 132, 213, 231\}$. -/
theorem section3_summary_chart :
    (∀ n : ℕ, 1 ≤ n → fertility PatternPerm.perm123 (targetPerm123 n) = n) ∧
      (∀ n : ℕ, 1 ≤ n → fertility PatternPerm.perm321 (targetPerm321 n) = n) ∧
      (∀ (n : ℕ) (hn : 1 ≤ n), fertility PatternPerm.perm312 (targetPerm312 n hn) = n) ∧
      (∀ (n : ℕ) (hn : 1 ≤ n), fertility PatternPerm.perm132 (targetPerm132 n hn) = n) ∧
      (∀ (n : ℕ) (hn : 6 ≤ n),
        fertility PatternPerm.perm213 (targetPerm213 n (by omega)) = n - 1) ∧
      (∀ (n : ℕ) (hn : 6 ≤ n),
        fertility PatternPerm.perm231 (targetPerm231 n (by omega)) = n - 1) :=
  ⟨fun _ hn ↦ theorem3_fertility_perm123 hn,
    fun _ hn ↦ fertility_targetPerm321 hn,
    theorem4_fertility_perm312,
    fertility_targetPerm132,
    fun _ hn ↦ theorem5_fertility_perm213 hn,
    fun _ hn ↦ fertility_targetPerm231 hn⟩

/-! ### 2. Section 4: Conjecture 4.1 (`future_directions.tex:3-5`) -/

/-- Set $A$ of fertility numbers achieved by permutations in $S_n$ under $\mathrm{SC}_\sigma$
(`future_directions.tex:3-5`). -/
def fertilitySet (σ : PatternPerm) (n : ℕ) : Set ℕ :=
  Set.range (fun π : Equiv.Perm (Fin n) ↦ fertility σ π)

theorem fertilitySet_def (σ : PatternPerm) (n : ℕ) :
    fertilitySet σ n = Set.range (fun π : Equiv.Perm (Fin n) ↦ fertility σ π) := by rfl

@[simp] theorem mem_fertilitySet_iff (σ : PatternPerm) (n f : ℕ) :
    f ∈ fertilitySet σ n ↔ ∃ π : Equiv.Perm (Fin n), fertility σ π = f :=
  Iff.rfl

/-- Computable finite set of fertility numbers achieved on `Equiv.Perm (Fin n)` under
$\mathrm{SC}_\sigma$. -/
def fertilityFinset (σ : PatternPerm) (n : ℕ) : Finset ℕ :=
  Finset.univ.image (fun π : Equiv.Perm (Fin n) ↦ fertility σ π)

theorem fertilityFinset_def (σ : PatternPerm) (n : ℕ) :
    fertilityFinset σ n = Finset.univ.image (fun π : Equiv.Perm (Fin n) ↦ fertility σ π) := by rfl

@[simp] theorem mem_fertilityFinset_iff (σ : PatternPerm) (n f : ℕ) :
    f ∈ fertilityFinset σ n ↔ ∃ π : Equiv.Perm (Fin n), fertility σ π = f := by
  simp [fertilityFinset_def]

@[simp] theorem coe_fertilityFinset (σ : PatternPerm) (n : ℕ) :
    (fertilityFinset σ n : Set ℕ) = fertilitySet σ n := by
  ext f
  simp

/-- By Corollary 3.6 (`fertility_permComp`), `fertilitySet` is invariant under complementing `σ`. -/
theorem fertilitySet_complement (σ : PatternPerm) (n : ℕ) :
    fertilitySet σ.complement n = fertilitySet σ n := by
  ext f
  simp only [mem_fertilitySet_iff]
  refine ⟨fun ⟨π, hπ⟩ ↦ ⟨permComp π, ?_⟩, fun ⟨π, hπ⟩ ↦ ⟨permComp π, cor1_fertility_permComp hπ⟩⟩
  have h := fertility_permComp σ.complement π
  rw [PatternPerm.complement_complement] at h
  exact h.trans hπ

/-- `fertilitySet` for `perm231` coincides with `fertilitySet` for `perm213` at every length `n`. -/
theorem fertilitySet_perm231_eq_perm213 (n : ℕ) :
    fertilitySet PatternPerm.perm231 n = fertilitySet PatternPerm.perm213 n := by
  rw [← PatternPerm.complement_perm213]
  exact fertilitySet_complement PatternPerm.perm213 n

/-- Equivalence of `PatternPerm.KemeklisFertilityConjecture` with the set-inclusion statement of
**Conjecture 4.1** (`future_directions.tex:3-5`): for all $n \ge 3$ and
$\sigma \in \{213, 231\}$, $\{1, \dots, 2^{n-3}\} \subseteq \mathrm{fertilitySet}\,\sigma\,n$. -/
theorem kemeklisFertilityConjecture_iff_subset :
    PatternPerm.KemeklisFertilityConjecture ↔
      ∀ n : ℕ, 3 ≤ n → ∀ σ ∈ ({PatternPerm.perm213, PatternPerm.perm231} : Finset PatternPerm),
        Set.Icc 1 (2 ^ (n - 3)) ⊆ fertilitySet σ n := by
  rw [PatternPerm.kemeklisFertilityConjecture_def]
  refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ forall_congr' fun σ ↦
    imp_congr_right fun _ ↦ ?_
  constructor
  · intro h f hf
    exact h f hf.1 hf.2
  · intro h f hf1 hf2
    exact h ⟨hf1, hf2⟩

/-- Conditional deduction of **Conjecture 4.1** (`future_directions.tex:3-5`) from the canonical
hypothesis `PatternPerm.KemeklisFertilityConjecture`. -/
theorem conjecture4_1_interval_subset (hK : PatternPerm.KemeklisFertilityConjecture) {n : ℕ}
    (hn : 3 ≤ n) {σ : PatternPerm}
    (hσ : σ ∈ ({PatternPerm.perm213, PatternPerm.perm231} : Finset PatternPerm)) :
    Set.Icc 1 (2 ^ (n - 3)) ⊆ fertilitySet σ n :=
  kemeklisFertilityConjecture_iff_subset.mp hK n hn σ hσ

/-- Complement symmetry reduces `PatternPerm.KemeklisFertilityConjecture` to `perm213` alone. -/
theorem kemeklisFertilityConjecture_iff_perm213 :
    PatternPerm.KemeklisFertilityConjecture ↔
      ∀ n : ℕ, 3 ≤ n → Set.Icc 1 (2 ^ (n - 3)) ⊆ fertilitySet PatternPerm.perm213 n := by
  rw [kemeklisFertilityConjecture_iff_subset]
  refine ⟨fun h n hn ↦ h n hn PatternPerm.perm213 (by simp), fun h n hn σ hσ ↦ ?_⟩
  rcases Finset.mem_insert.mp hσ with rfl | h231
  · exact h n hn
  · rw [Finset.mem_singleton.mp h231, fertilitySet_perm231_eq_perm213]
    exact h n hn

/-! ### 3. Unconditional verification for $n = 3, 4, 5$ and endpoint sharpness -/

private def perm34521 : Equiv.Perm (Fin 5) :=
  Equiv.Perm.ofWord [2, 3, 4, 1, 0] (by decide)

private def perm23451 : Equiv.Perm (Fin 5) :=
  Equiv.Perm.ofWord [1, 2, 3, 4, 0] (by decide)

private lemma fertility_fin5_witnesses_perm213 :
    fertility PatternPerm.perm213 (permRev (1 : Equiv.Perm (Fin 5))) = 1 ∧
      fertility PatternPerm.perm213 perm34521 = 2 ∧
      fertility PatternPerm.perm213 perm13524 = 3 ∧
      fertility PatternPerm.perm213 perm23451 = 4 ∧
      fertility PatternPerm.perm213 (1 : Equiv.Perm (Fin 5)) = 8 := by
  refine ⟨by decide, by decide, fertility_13524_perm213, by decide, by decide⟩

/-- Unconditional verification of **Conjecture 4.1** for $n \in \{3, 4, 5\}$ and both
$\sigma \in \{213, 231\}$ (`future_directions.tex:2-5`): $\{1, \dots, 2^{n-3}\} \subseteq
\mathrm{fertilitySet}\,\sigma\,n$. -/
theorem conjecture4_1_verified_up_to_five {n : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5) {σ : PatternPerm}
    (hσ : σ ∈ ({PatternPerm.perm213, PatternPerm.perm231} : Finset PatternPerm)) :
    Set.Icc 1 (2 ^ (n - 3)) ⊆ fertilitySet σ n := by
  suffices h213 : Set.Icc 1 (2 ^ (n - 3)) ⊆ fertilitySet PatternPerm.perm213 n by
    rcases Finset.mem_insert.mp hσ with rfl | h231
    · exact h213
    · rwa [Finset.mem_singleton.mp h231, fertilitySet_perm231_eq_perm213]
  intro f ⟨hf1, hf2⟩
  rw [mem_fertilitySet_iff]
  rcases (show n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl
  · have hf_eq : f = 1 := by norm_num at hf2; omega
    subst hf_eq
    exact ⟨PatternPerm.perm321.perm, Equiv.Perm.consecutiveFertility_fin3_witness.1⟩
  · norm_num at hf2
    rcases (show f = 1 ∨ f = 2 by omega) with rfl | rfl
    · exact ⟨permRev 1, fertility_4321_perm213⟩
    · exact ⟨PatternPerm.perm1243.perm, fertility_1243_perm213⟩
  · norm_num at hf2
    obtain ⟨w1, w2, w3, w4, _⟩ := fertility_fin5_witnesses_perm213
    rcases (show f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 by omega) with rfl | rfl | rfl | rfl
    · exact ⟨permRev 1, w1⟩
    · exact ⟨perm34521, w2⟩
    · exact ⟨perm13524, w3⟩
    · exact ⟨perm23451, w4⟩

/-- Strict inclusion form (`⊂`) of **Conjecture 4.1** verified unconditionally for
$n \in \{3, 4, 5\}$ and $\sigma \in \{213, 231\}$: $\{1, \dots, 2^{n-3}\} \subset
\mathrm{fertilitySet}\,\sigma\,n$ (witnessed by $2^{n-2} \in \mathrm{fertilitySet}\,\sigma\,n$). -/
theorem conjecture4_1_ssubset_up_to_five {n : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5) {σ : PatternPerm}
    (hσ : σ ∈ ({PatternPerm.perm213, PatternPerm.perm231} : Finset PatternPerm)) :
    Set.Icc 1 (2 ^ (n - 3)) ⊂ fertilitySet σ n := by
  refine Set.ssubset_iff_of_subset (conjecture4_1_verified_up_to_five hn3 hn5 hσ) |>.mpr ?_
  have hmem213 : 2 ^ (n - 2) ∈ fertilitySet PatternPerm.perm213 n := by
    rw [mem_fertilitySet_iff]
    rcases (show n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl
    · exact ⟨1, Equiv.Perm.consecutiveFertility_fin3_witness.2.1⟩
    · exact ⟨1, fertility_1234_perm213⟩
    · exact ⟨1, fertility_fin5_witnesses_perm213.2.2.2.2⟩
  have hmem : 2 ^ (n - 2) ∈ fertilitySet σ n := by
    rcases Finset.mem_insert.mp hσ with rfl | h231
    · exact hmem213
    · rwa [Finset.mem_singleton.mp h231, fertilitySet_perm231_eq_perm213]
  refine ⟨2 ^ (n - 2), hmem, fun ⟨_, hle⟩ ↦ ?_⟩
  rcases (show n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl <;> norm_num at hle

/-- Exact fertility spectrum on $S_4$ (`Fin 4`) and sharpness of the upper endpoint $2^{n-3}$ in
**Conjecture 4.1**: for $\sigma \in \{213, 231\}$,
$\mathrm{fertilitySet}\,\sigma\,4 = \{0, 1, 2, 4\}$, so
$2^{4-3} + 1 = 3 \notin \mathrm{fertilitySet}\,\sigma\,4$. -/
theorem conjecture4_1_upper_bound_sharp_fin4 {σ : PatternPerm}
    (hσ : σ ∈ ({PatternPerm.perm213, PatternPerm.perm231} : Finset PatternPerm)) :
    fertilityFinset PatternPerm.perm213 4 = {0, 1, 2, 4} ∧ 3 ∉ fertilitySet σ 4 := by
  have hfin : fertilityFinset PatternPerm.perm213 4 = {0, 1, 2, 4} := by decide
  refine ⟨hfin, ?_⟩
  have hnot213 : 3 ∉ fertilitySet PatternPerm.perm213 4 := by
    rw [← coe_fertilityFinset, hfin]
    decide
  rcases Finset.mem_insert.mp hσ with rfl | h231
  · exact hnot213
  · rwa [Finset.mem_singleton.mp h231, fertilitySet_perm231_eq_perm213]

end Papers.arxiv_2408_05378

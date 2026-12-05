module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seamus Albion, Theresia Eisenkölbl, Ilse
   Fischer, Moritz Gangl, Hans Höngesberg, Christian Krattenthaler, Martin Rubey, "A
   Generalization of Conjugation of Integer Partitions", arXiv:2407.16043,
   https://arxiv.org/abs/2407.16043, DOI: https://doi.org/10.37236/13489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16043.EmptyGeneratingFunction
public import Papers.arxiv_2407_16043.RemainderReduce
public import Papers.arxiv_2407_16043.StrictInvolution

/-!
# General $s$-Conjugation Involution and Main Symmetry Theorem (`arXiv:2407.16043`)

Constructs the general $s$-conjugation involution on integer partitions of $n$ for every positive
modulus $s$, proving that it fixes the remainder sequence $\boldsymbol{\rho}_s(\lambda)$ and
interchanges the statistics $r_s(\lambda)$ (`partDivCount s`) and $c_s(\lambda)$ (`sCellCount s`),
and deduces the symmetry of refined partition counts, bivariate partition polynomials, and
multivariate generating series (`rc.tex`).

## Main declarations

- **Diagram-level involution**: `RemainderDiagram.generalDiagramEquiv`, conjugating yellow-free
  diagonal reflection by `RemainderDiagram.reduceDiagramEquiv` on compatible remainder diagrams,
  preserving `interior.card` and swapping `rStat` and `cStat`.
- **General partition involution**: `generalInvolution`, `generalInvolution_def`,
  `ofPartition_generalInvolution`, `remSeq_generalInvolution`, `generalInvolution_involutive`,
  `partDivCount_generalInvolution`, `sCellCount_generalInvolution`, `generalInvolutionEquiv`,
  `generalInvolutionRemEquiv`, `generalInvolutionStatsEquiv`, and the reduced-diagram criteria
  `generalInvolution_eq_of_generalDiagramEquiv` and `generalInvolution_eq_iff_reduceDiagramEquiv`.
- **Specializations**: `generalInvolution_eq_strictInvolution`,
  `generalInvolution_eq_constOneInvolution`, `generalInvolution_one`.
- **Main enumerative and generating-function symmetries**: `partCount_symm`,
  `card_partitions_with_remSeq_stats_symm`, `sum_partitions_with_remSeq_rc_pow_symm`,
  `sum_partitions_rc_pow_symm`, `coeffRC_partSeries_symm`, `coeffRC_emptyPartSeries_symm`,
  `swapRC`, `swapRC_partSeries`, `swapRC_emptyPartSeries`.

## Source correspondence

- `Construction \ref{general}` (`rc.tex:1338-1348`): `RemainderDiagram.generalDiagramEquiv`,
  `generalInvolution`, `generalInvolution_def`, `ofPartition_generalInvolution`,
  `remSeq_generalInvolution`, `generalInvolution_involutive`, `partDivCount_generalInvolution`,
  `sCellCount_generalInvolution`, `generalInvolutionEquiv`, `generalInvolutionRemEquiv`,
  `generalInvolutionStatsEquiv`.
- Specializations (`rc.tex:117-118, 163, 184-196, 1343`):
  `generalInvolution_eq_strictInvolution`, `generalInvolution_eq_constOneInvolution`,
  `generalInvolution_one`.
- `Theorem \ref{main}` (`rc.tex:282-286`): `partCount_symm`,
  `card_partitions_with_remSeq_stats_symm`.
- Bivariate polynomial and generating-series symmetry (`rc.tex:272-275, 1385-1387`):
  `sum_partitions_with_remSeq_rc_pow_symm`, `sum_partitions_rc_pow_symm`,
  `coeffRC_partSeries_symm`, `coeffRC_emptyPartSeries_symm`, `swapRC`, `swapRC_partSeries`,
  `swapRC_emptyPartSeries`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_16043

open YoungDiagram hiding ofPartition transpose

namespace RemainderDiagram

/-! ### Diagram-Level Involution on Compatible Remainder Diagrams -/

private lemma transpose_congr {A B : RemainderDiagram}
    (hA : A.yellow = ∅) (hB : B.yellow = ∅) (h : A = B) :
    A.transpose hA = B.transpose hB := by
  subst h; rfl

/-- Diagonal reflection restricted to yellow-free remainder diagrams with `m` coloured cells. -/
def transposeCardEquiv (m : ℕ) :
    {D : RemainderDiagram // D.yellow = ∅ ∧ D.coloured.card = m} ≃
      {D : RemainderDiagram // D.yellow = ∅ ∧ D.coloured.card = m} where
  toFun D := ⟨D.1.transpose D.2.1, yellow_transpose D.1 D.2.1,
    (coloured_card_transpose D.1 D.2.1).trans D.2.2⟩
  invFun D := ⟨D.1.transpose D.2.1, yellow_transpose D.1 D.2.1,
    (coloured_card_transpose D.1 D.2.1).trans D.2.2⟩
  left_inv D := Subtype.ext (transpose_transpose D.1 D.2.1)
  right_inv D := Subtype.ext (transpose_transpose D.1 D.2.1)

@[simp, grind =]
theorem transposeCardEquiv_apply (m : ℕ)
    (D : {D : RemainderDiagram // D.yellow = ∅ ∧ D.coloured.card = m}) :
    (transposeCardEquiv m D).1 = D.1.transpose D.2.1 := by rfl

@[simp, grind =]
theorem transposeCardEquiv_symm_eq (m : ℕ) :
    (transposeCardEquiv m).symm = transposeCardEquiv m := by rfl

@[simp, grind =]
theorem transposeCardEquiv_involutive (m : ℕ)
    (D : {D : RemainderDiagram // D.yellow = ∅ ∧ D.coloured.card = m}) :
    transposeCardEquiv m (transposeCardEquiv m D) = D :=
  Subtype.ext (transpose_transpose D.1 D.2.1)

/-- Involution equivalence on remainder diagrams compatible with `rem`, obtained by reducing to a
yellow-free diagram via `reduceDiagramEquiv rem`, transposing across the main diagonal, and
applying `(reduceDiagramEquiv rem).symm`. -/
noncomputable def generalDiagramEquiv (rem : List ℕ) :
    {D : RemainderDiagram // D.IsCompatible rem} ≃
      {D : RemainderDiagram // D.IsCompatible rem} :=
  ((reduceDiagramEquiv rem).trans (transposeCardEquiv rem.length)).trans
    (reduceDiagramEquiv rem).symm

/-- Explicit composite formula for `generalDiagramEquiv`. -/
theorem generalDiagramEquiv_def (rem : List ℕ) :
    generalDiagramEquiv rem =
      ((reduceDiagramEquiv rem).trans (transposeCardEquiv rem.length)).trans
        (reduceDiagramEquiv rem).symm := by rfl

/-- Underlying diagram of `generalDiagramEquiv rem D` in terms of `reduceDiagramEquiv` and
`transpose`. -/
theorem val_generalDiagramEquiv (rem : List ℕ)
    (D : {D : RemainderDiagram // D.IsCompatible rem}) :
    (generalDiagramEquiv rem D).1 =
      ((reduceDiagramEquiv rem).symm
        (transposeCardEquiv rem.length (reduceDiagramEquiv rem D))).1 := by rfl

@[simp, grind =]
theorem generalDiagramEquiv_symm_eq (rem : List ℕ) :
    (generalDiagramEquiv rem).symm = generalDiagramEquiv rem := by
  ext D : 1
  rfl

@[simp, grind =]
theorem generalDiagramEquiv_involutive (rem : List ℕ)
    (D : {D : RemainderDiagram // D.IsCompatible rem}) :
    generalDiagramEquiv rem (generalDiagramEquiv rem D) = D := by
  change (reduceDiagramEquiv rem).symm (transposeCardEquiv rem.length
    (reduceDiagramEquiv rem ((reduceDiagramEquiv rem).symm
      (transposeCardEquiv rem.length (reduceDiagramEquiv rem D))))) = D
  rw [Equiv.apply_symm_apply, transposeCardEquiv_involutive, Equiv.symm_apply_apply]

/-- `generalDiagramEquiv rem` preserves `interior.card` because forward reduction adds `wmaj rem`,
transposition preserves diagram size, and inverse reduction subtracts `wmaj rem`. -/
@[simp, grind =]
theorem card_interior_generalDiagramEquiv (rem : List ℕ)
    (D : {D : RemainderDiagram // D.IsCompatible rem}) :
    (generalDiagramEquiv rem D).1.interior.card = D.1.interior.card := by
  set μ := reduceDiagramEquiv rem D
  have hback := card_interior_reduceDiagramEquiv_symm_add_wmaj rem
    (transposeCardEquiv rem.length μ)
  have hmid : (transposeCardEquiv rem.length μ).1.interior.card =
      D.1.interior.card + wmaj rem := by
    rw [transposeCardEquiv_apply, interior_transpose, YoungDiagram.card_transpose,
      card_interior_reduceDiagramEquiv]
  change ((reduceDiagramEquiv rem).symm (transposeCardEquiv rem.length μ)).1.interior.card =
    D.1.interior.card
  omega

/-- `generalDiagramEquiv rem` sends `cStat` to `rStat`. -/
@[simp, grind =]
theorem rStat_generalDiagramEquiv (rem : List ℕ)
    (D : {D : RemainderDiagram // D.IsCompatible rem}) :
    (generalDiagramEquiv rem D).1.rStat = D.1.cStat := by
  rw [val_generalDiagramEquiv, rStat_reduceDiagramEquiv_symm, transposeCardEquiv_apply,
    rStat_transpose, cStat_reduceDiagramEquiv]

/-- `generalDiagramEquiv rem` sends `rStat` to `cStat`. -/
@[simp, grind =]
theorem cStat_generalDiagramEquiv (rem : List ℕ)
    (D : {D : RemainderDiagram // D.IsCompatible rem}) :
    (generalDiagramEquiv rem D).1.cStat = D.1.rStat := by
  rw [val_generalDiagramEquiv, cStat_reduceDiagramEquiv_symm, transposeCardEquiv_apply,
    cStat_transpose, rStat_reduceDiagramEquiv]

/-- `generalDiagramEquiv rem` preserves `coloured.card = rem.length`. -/
@[simp, grind =]
theorem coloured_card_generalDiagramEquiv (rem : List ℕ)
    (D : {D : RemainderDiagram // D.IsCompatible rem}) :
    (generalDiagramEquiv rem D).1.coloured.card = rem.length :=
  (generalDiagramEquiv rem D).2.1

/-- Any remainder diagram compatible with a strictly increasing sequence `rem` is yellow-free. -/
theorem yellow_eq_empty_of_isCompatible_of_pairwise_lt {rem : List ℕ}
    (hinc : rem.Pairwise (· < ·)) {D : RemainderDiagram} (hD : D.IsCompatible rem) :
    D.yellow = ∅ := by
  have heq : (reduceDiagramEquiv rem ⟨D, hD⟩).1 = D :=
    val_reduceDiagramEquiv_of_pairwise_lt hinc ⟨D, hD⟩
  rw [← heq]
  exact (reduceDiagramEquiv rem ⟨D, hD⟩).2.1

/-- When `rem` is strictly increasing, `generalDiagramEquiv rem` reduces directly to diagonal
transposition. -/
theorem val_generalDiagramEquiv_of_pairwise_lt {rem : List ℕ} (hinc : rem.Pairwise (· < ·))
    (D : {D : RemainderDiagram // D.IsCompatible rem}) (hy : D.1.yellow = ∅) :
    (generalDiagramEquiv rem D).1 = D.1.transpose hy := by
  rw [val_generalDiagramEquiv, val_reduceDiagramEquiv_symm_of_pairwise_lt hinc,
    transposeCardEquiv_apply]
  exact transpose_congr _ hy (val_reduceDiagramEquiv_of_pairwise_lt hinc D)

/-- Two `rem`-compatible diagrams correspond under `generalDiagramEquiv rem` iff their yellow-free
reductions under `reduceDiagramEquiv rem` are transposes of each other. -/
theorem generalDiagramEquiv_eq_iff (rem : List ℕ)
    (D₁ D₂ : {D : RemainderDiagram // D.IsCompatible rem}) :
    generalDiagramEquiv rem D₁ = D₂ ↔
      (reduceDiagramEquiv rem D₂).1 =
        (reduceDiagramEquiv rem D₁).1.transpose (reduceDiagramEquiv rem D₁).2.1 := by
  change (reduceDiagramEquiv rem).symm
      (transposeCardEquiv rem.length (reduceDiagramEquiv rem D₁)) = D₂ ↔ _
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, transposeCardEquiv_apply, eq_comm]

/-- Compatibility of `generalDiagramEquiv` with `reducePartitionEquiv` via `transpose` on
yellow-free diagrams. -/
theorem val_reduceDiagramEquiv_generalDiagramEquiv (rem : List ℕ)
    (D : {D : RemainderDiagram // D.IsCompatible rem}) :
    (reduceDiagramEquiv rem (generalDiagramEquiv rem D)).1 =
      (reduceDiagramEquiv rem D).1.transpose (reduceDiagramEquiv rem D).2.1 := by
  exact ((generalDiagramEquiv_eq_iff rem D (generalDiagramEquiv rem D)).mp rfl)

end RemainderDiagram

/-! ### General $s$-Conjugation Involution on Integer Partitions -/

private lemma ofPartition_equivCast (s : ℕ) {a b : ℕ} (h : a = b) (μ : Nat.Partition a) :
    RemainderDiagram.ofPartition s (Equiv.cast (congrArg Nat.Partition h) μ) =
      RemainderDiagram.ofPartition s μ := by
  subst h; rfl

private lemma remSeq_equivCast (s : ℕ) {a b : ℕ} (h : a = b) (μ : Nat.Partition a) :
    remSeq s (Equiv.cast (congrArg Nat.Partition h) μ) = remSeq s μ := by
  subst h; rfl

private lemma val_generalDiagramEquiv_congr {rem₁ rem₂ : List ℕ} (hrem : rem₁ = rem₂)
    {D₁ : {D : RemainderDiagram // D.IsCompatible rem₁}}
    {D₂ : {D : RemainderDiagram // D.IsCompatible rem₂}} (hD : D₁.1 = D₂.1) :
    (RemainderDiagram.generalDiagramEquiv rem₁ D₁).1 =
      (RemainderDiagram.generalDiagramEquiv rem₂ D₂).1 := by
  subst hrem
  obtain rfl : D₁ = D₂ := Subtype.ext hD
  rfl

/-- Partition size identity `s * |κ⁺.interior| + |rem_s(λ)| = n` for the unreduced transposed
diagram `κ⁺` of `lam : Nat.Partition n`. -/
theorem mul_interior_card_generalDiagramEquiv_ofPartition_add_sum_remSeq (s : ℕ) {n : ℕ}
    (lam : Nat.Partition n) :
    s * (RemainderDiagram.generalDiagramEquiv (remSeq s lam)
      ⟨RemainderDiagram.ofPartition s lam,
        RemainderDiagram.isCompatible_ofPartition s lam⟩).1.interior.card +
      (remSeq s lam).sum = n := by
  rw [RemainderDiagram.card_interior_generalDiagramEquiv,
    RemainderDiagram.mul_interior_card_ofPartition_add_sum_remSeq]

/-- General $s$-conjugation involution on partitions of `n` for `0 < s`:
1. Reduces `ofPartition s lam` via `reduceDiagramEquiv (remSeq s lam)` to a yellow-free diagram
   $\mu^+$.
2. Transposes $\mu^+$ via `RemainderDiagram.transpose` and applies
   `(reduceDiagramEquiv (remSeq s lam)).symm` to $[\mu^+]'$ to obtain $\kappa^+$ compatible with
   `remSeq s lam`.
3. Applies `RemainderDiagram.blowUpInsert` ($\kappa^+ \leftarrow_s \boldsymbol{\rho}_s(\lambda)$)
   and casts along `s * |κ⁺.interior| + |rem_s(λ)| = n`. -/
noncomputable def generalInvolution {s : ℕ} (hs : 0 < s) {n : ℕ}
    (lam : Nat.Partition n) : Nat.Partition n :=
  let rem := remSeq s lam
  let muPlus := RemainderDiagram.reduceDiagramEquiv rem
    ⟨RemainderDiagram.ofPartition s lam, RemainderDiagram.isCompatible_ofPartition s lam⟩
  let kappaPlus := (RemainderDiagram.reduceDiagramEquiv rem).symm
    (RemainderDiagram.transposeCardEquiv rem.length muPlus)
  Equiv.cast
    (congrArg Nat.Partition
      (mul_interior_card_generalDiagramEquiv_ofPartition_add_sum_remSeq s lam))
    (RemainderDiagram.blowUpInsert hs kappaPlus.1 rem kappaPlus.2.1.symm
      (fun _ hr ↦ pos_of_mem_remSeq hr) (fun _ hr ↦ lt_of_mem_remSeq hs hr)
      kappaPlus.2.isRowCompatible)

/-- Explicit three-step formula for `generalInvolution`. -/
theorem generalInvolution_def {s : ℕ} (hs : 0 < s) {n : ℕ} (lam : Nat.Partition n) :
    generalInvolution hs lam =
      let kappaPlus := RemainderDiagram.generalDiagramEquiv (remSeq s lam)
        ⟨RemainderDiagram.ofPartition s lam, RemainderDiagram.isCompatible_ofPartition s lam⟩
      Equiv.cast
        (congrArg Nat.Partition
          (mul_interior_card_generalDiagramEquiv_ofPartition_add_sum_remSeq s lam))
        (RemainderDiagram.blowUpInsert hs kappaPlus.1 (remSeq s lam) kappaPlus.2.1.symm
          (fun _ hr ↦ pos_of_mem_remSeq hr) (fun _ hr ↦ lt_of_mem_remSeq hs hr)
          kappaPlus.2.isRowCompatible) := by rfl

/-- The extended remainder diagram of `generalInvolution hs lam` is the image of
`ofPartition s lam` under `RemainderDiagram.generalDiagramEquiv (remSeq s lam)`. -/
theorem ofPartition_generalInvolution {s : ℕ} (hs : 0 < s) {n : ℕ} (lam : Nat.Partition n) :
    RemainderDiagram.ofPartition s (generalInvolution hs lam) =
      (RemainderDiagram.generalDiagramEquiv (remSeq s lam)
        ⟨RemainderDiagram.ofPartition s lam,
          RemainderDiagram.isCompatible_ofPartition s lam⟩).1 := by
  rw [generalInvolution_def]
  dsimp only
  rw [ofPartition_equivCast s
    (mul_interior_card_generalDiagramEquiv_ofPartition_add_sum_remSeq s lam)]
  exact RemainderDiagram.ofPartition_blowUpInsert hs _ (remSeq s lam)
    (fun _ hr ↦ pos_of_mem_remSeq hr) (fun _ hr ↦ lt_of_mem_remSeq hs hr)
    (RemainderDiagram.generalDiagramEquiv (remSeq s lam)
      ⟨RemainderDiagram.ofPartition s lam,
        RemainderDiagram.isCompatible_ofPartition s lam⟩).2

/-- `generalInvolution` preserves the modulo-`s` remainder sequence `remSeq s`. -/
@[simp, grind =]
theorem remSeq_generalInvolution {s : ℕ} (hs : 0 < s) {n : ℕ} (lam : Nat.Partition n) :
    remSeq s (generalInvolution hs lam) = remSeq s lam := by
  rw [generalInvolution_def]
  dsimp only
  rw [remSeq_equivCast s
    (mul_interior_card_generalDiagramEquiv_ofPartition_add_sum_remSeq s lam),
    RemainderDiagram.remSeq_blowUpInsert]

/-- Sufficient criterion for `generalInvolution hs lam = μ` from `remSeq` equality and
`generalDiagramEquiv` on `ofPartition s`. -/
theorem generalInvolution_eq_of_generalDiagramEquiv {s : ℕ} (hs : 0 < s) {n : ℕ}
    {lam μ : Nat.Partition n} (hrem : remSeq s μ = remSeq s lam)
    (hdiag : (RemainderDiagram.generalDiagramEquiv (remSeq s lam)
      ⟨RemainderDiagram.ofPartition s lam,
        RemainderDiagram.isCompatible_ofPartition s lam⟩).1 =
      RemainderDiagram.ofPartition s μ) :
    generalInvolution hs lam = μ := by
  let e := RemainderDiagram.compatibleRemainderDiagramEquiv (n := n) hs (remSeq s lam)
    (fun _ hr ↦ pos_of_mem_remSeq hr) (fun _ hr ↦ lt_of_mem_remSeq hs hr)
  have heq : (⟨generalInvolution hs lam, remSeq_generalInvolution hs lam⟩ :
      {ν : Nat.Partition n // remSeq s ν = remSeq s lam}) = ⟨μ, hrem⟩ := by
    apply e.injective
    apply Subtype.ext
    rw [RemainderDiagram.compatibleRemainderDiagramEquiv_apply,
      RemainderDiagram.compatibleRemainderDiagramEquiv_apply,
      ofPartition_generalInvolution, hdiag]
  exact congrArg Subtype.val heq

/-- Two partitions `lam, μ : Nat.Partition n` satisfy `generalInvolution hs lam = μ` iff they share
the same remainder sequence `rem = remSeq s lam` and their yellow-free reduced diagrams under
`reduceDiagramEquiv rem` are transposes of each other. -/
theorem generalInvolution_eq_iff_reduceDiagramEquiv {s : ℕ} (hs : 0 < s) {n : ℕ}
    (lam μ : Nat.Partition n) :
    generalInvolution hs lam = μ ↔
      ∃ hrem : remSeq s μ = remSeq s lam,
        (RemainderDiagram.reduceDiagramEquiv (remSeq s lam)
          ⟨RemainderDiagram.ofPartition s μ,
            hrem ▸ RemainderDiagram.isCompatible_ofPartition s μ⟩).1 =
          (RemainderDiagram.reduceDiagramEquiv (remSeq s lam)
            ⟨RemainderDiagram.ofPartition s lam,
              RemainderDiagram.isCompatible_ofPartition s lam⟩).1.transpose
            (RemainderDiagram.reduceDiagramEquiv (remSeq s lam)
              ⟨RemainderDiagram.ofPartition s lam,
                RemainderDiagram.isCompatible_ofPartition s lam⟩).2.1 := by
  constructor
  · rintro rfl
    refine ⟨remSeq_generalInvolution hs lam, ?_⟩
    set D₀ : {D : RemainderDiagram // D.IsCompatible (remSeq s lam)} :=
      ⟨RemainderDiagram.ofPartition s lam, RemainderDiagram.isCompatible_ofPartition s lam⟩
    have hsub : (⟨RemainderDiagram.ofPartition s (generalInvolution hs lam),
        remSeq_generalInvolution hs lam ▸
          RemainderDiagram.isCompatible_ofPartition s (generalInvolution hs lam)⟩ :
        {D : RemainderDiagram // D.IsCompatible (remSeq s lam)}) =
        RemainderDiagram.generalDiagramEquiv (remSeq s lam) D₀ :=
      Subtype.ext (ofPartition_generalInvolution hs lam)
    rw [hsub]
    exact RemainderDiagram.val_reduceDiagramEquiv_generalDiagramEquiv (remSeq s lam) D₀
  · rintro ⟨hrem, hred⟩
    apply generalInvolution_eq_of_generalDiagramEquiv hs hrem
    have heq := (RemainderDiagram.generalDiagramEquiv_eq_iff (remSeq s lam)
      ⟨RemainderDiagram.ofPartition s lam, RemainderDiagram.isCompatible_ofPartition s lam⟩
      ⟨RemainderDiagram.ofPartition s μ,
        hrem ▸ RemainderDiagram.isCompatible_ofPartition s μ⟩).mpr hred
    exact congrArg Subtype.val heq

/-- `generalInvolution` is an involution on `Nat.Partition n`. -/
@[simp, grind =]
theorem generalInvolution_involutive {s : ℕ} (hs : 0 < s) {n : ℕ} (lam : Nat.Partition n) :
    generalInvolution hs (generalInvolution hs lam) = lam := by
  set μ := generalInvolution hs lam
  have hrem1 : remSeq s μ = remSeq s lam := remSeq_generalInvolution hs lam
  have hrem2 : remSeq s (generalInvolution hs μ) = remSeq s lam :=
    (remSeq_generalInvolution hs μ).trans hrem1
  have hof : RemainderDiagram.ofPartition s (generalInvolution hs μ) =
      RemainderDiagram.ofPartition s lam := by
    rw [ofPartition_generalInvolution hs μ]
    have hcongr := val_generalDiagramEquiv_congr hrem1
      (D₁ := ⟨RemainderDiagram.ofPartition s μ, RemainderDiagram.isCompatible_ofPartition s μ⟩)
      (D₂ := RemainderDiagram.generalDiagramEquiv (remSeq s lam)
        ⟨RemainderDiagram.ofPartition s lam, RemainderDiagram.isCompatible_ofPartition s lam⟩)
      (ofPartition_generalInvolution hs lam)
    rw [hcongr, RemainderDiagram.generalDiagramEquiv_involutive]
  let e := RemainderDiagram.compatibleRemainderDiagramEquiv (n := n) hs (remSeq s lam)
    (fun _ hr ↦ pos_of_mem_remSeq hr) (fun _ hr ↦ lt_of_mem_remSeq hs hr)
  have heq : (⟨generalInvolution hs μ, hrem2⟩ :
      {ν : Nat.Partition n // remSeq s ν = remSeq s lam}) = ⟨lam, rfl⟩ := by
    apply e.injective
    apply Subtype.ext
    rw [RemainderDiagram.compatibleRemainderDiagramEquiv_apply,
      RemainderDiagram.compatibleRemainderDiagramEquiv_apply, hof]
  exact congrArg Subtype.val heq

/-- `generalInvolution` sends $c_s(\lambda)$ to $r_s(\lambda)$. -/
@[simp, grind =]
theorem partDivCount_generalInvolution {s : ℕ} (hs : 0 < s) {n : ℕ} (lam : Nat.Partition n) :
    partDivCount s (generalInvolution hs lam) = sCellCount s lam := by
  rw [← RemainderDiagram.rStat_ofPartition, ofPartition_generalInvolution,
    RemainderDiagram.rStat_generalDiagramEquiv, RemainderDiagram.cStat_ofPartition]

/-- `generalInvolution` sends $r_s(\lambda)$ to $c_s(\lambda)$. -/
@[simp, grind =]
theorem sCellCount_generalInvolution {s : ℕ} (hs : 0 < s) {n : ℕ} (lam : Nat.Partition n) :
    sCellCount s (generalInvolution hs lam) = partDivCount s lam := by
  rw [← RemainderDiagram.cStat_ofPartition, ofPartition_generalInvolution,
    RemainderDiagram.cStat_generalDiagramEquiv, RemainderDiagram.rStat_ofPartition]

/-- `generalInvolution` bundled as a self-inverse equivalence on `Nat.Partition n`. -/
noncomputable def generalInvolutionEquiv {s n : ℕ} (hs : 0 < s) :
    Nat.Partition n ≃ Nat.Partition n where
  toFun := generalInvolution hs
  invFun := generalInvolution hs
  left_inv := generalInvolution_involutive hs
  right_inv := generalInvolution_involutive hs

@[simp, grind =]
theorem generalInvolutionEquiv_apply {s n : ℕ} (hs : 0 < s) (lam : Nat.Partition n) :
    generalInvolutionEquiv hs lam = generalInvolution hs lam := by rfl

@[simp, grind =]
theorem generalInvolutionEquiv_symm_eq {s n : ℕ} (hs : 0 < s) :
    (generalInvolutionEquiv (n := n) hs).symm = generalInvolutionEquiv hs := by rfl

/-- `generalInvolution` restricted to partitions of `n` with fixed remainder sequence `rem`. -/
noncomputable def generalInvolutionRemEquiv {s n : ℕ} (hs : 0 < s) (rem : List ℕ) :
    {lam : Nat.Partition n // remSeq s lam = rem} ≃
      {lam : Nat.Partition n // remSeq s lam = rem} where
  toFun lam := ⟨generalInvolution hs lam.1, (remSeq_generalInvolution hs lam.1).trans lam.2⟩
  invFun lam := ⟨generalInvolution hs lam.1, (remSeq_generalInvolution hs lam.1).trans lam.2⟩
  left_inv lam := Subtype.ext (generalInvolution_involutive hs lam.1)
  right_inv lam := Subtype.ext (generalInvolution_involutive hs lam.1)

@[simp, grind =]
theorem generalInvolutionRemEquiv_apply {s n : ℕ} (hs : 0 < s) (rem : List ℕ)
    (lam : {lam : Nat.Partition n // remSeq s lam = rem}) :
    (generalInvolutionRemEquiv hs rem lam).1 = generalInvolution hs lam.1 := by rfl

/-- `generalInvolutionRemEquiv` is self-inverse on partitions with fixed remainder sequence. -/
@[simp, grind =]
theorem generalInvolutionRemEquiv_symm_eq {s n : ℕ} (hs : 0 < s) (rem : List ℕ) :
    (generalInvolutionRemEquiv (n := n) hs rem).symm = generalInvolutionRemEquiv hs rem := by rfl

/-- Bijection between partitions of `n` with remainder sequence `rem` and statistics `(r, c)` and
those with remainder sequence `rem` and statistics `(c, r)`. -/
noncomputable def generalInvolutionStatsEquiv {s n : ℕ} (hs : 0 < s) (rem : List ℕ) (r c : ℕ) :
    {lam : Nat.Partition n // remSeq s lam = rem ∧ partDivCount s lam = r ∧ sCellCount s lam = c} ≃
      {lam : Nat.Partition n //
        remSeq s lam = rem ∧ partDivCount s lam = c ∧ sCellCount s lam = r} where
  toFun lam := ⟨generalInvolution hs lam.1,
    (remSeq_generalInvolution hs lam.1).trans lam.2.1,
    (partDivCount_generalInvolution hs lam.1).trans lam.2.2.2,
    (sCellCount_generalInvolution hs lam.1).trans lam.2.2.1⟩
  invFun lam := ⟨generalInvolution hs lam.1,
    (remSeq_generalInvolution hs lam.1).trans lam.2.1,
    (partDivCount_generalInvolution hs lam.1).trans lam.2.2.2,
    (sCellCount_generalInvolution hs lam.1).trans lam.2.2.1⟩
  left_inv lam := Subtype.ext (generalInvolution_involutive hs lam.1)
  right_inv lam := Subtype.ext (generalInvolution_involutive hs lam.1)

@[simp, grind =]
theorem generalInvolutionStatsEquiv_apply {s n : ℕ} (hs : 0 < s) (rem : List ℕ) (r c : ℕ)
    (lam : {lam : Nat.Partition n //
      remSeq s lam = rem ∧ partDivCount s lam = r ∧ sCellCount s lam = c}) :
    (generalInvolutionStatsEquiv hs rem r c lam).1 = generalInvolution hs lam.1 := by rfl

@[simp, grind =]
theorem generalInvolutionStatsEquiv_symm_eq {s n : ℕ} (hs : 0 < s) (rem : List ℕ) (r c : ℕ) :
    (generalInvolutionStatsEquiv (n := n) hs rem r c).symm =
      generalInvolutionStatsEquiv hs rem c r := by rfl

/-! ### Specializations of `generalInvolution` -/

/-- When `remSeq s lam` is strictly increasing, `generalInvolution` coincides with
`strictInvolution`. -/
theorem generalInvolution_eq_strictInvolution {s : ℕ} (hs : 0 < s) {n : ℕ} (lam : Nat.Partition n)
    (hinc : (remSeq s lam).Pairwise (· < ·)) :
    generalInvolution hs lam = strictInvolution hs lam hinc := by
  apply generalInvolution_eq_of_generalDiagramEquiv hs (remSeq_strictInvolution hs lam hinc)
  rw [ofPartition_strictInvolution hs lam hinc]
  exact RemainderDiagram.val_generalDiagramEquiv_of_pairwise_lt hinc
    ⟨RemainderDiagram.ofPartition s lam, RemainderDiagram.isCompatible_ofPartition s lam⟩
    (RemainderDiagram.outer_of_strictMono_remSeq lam hinc).1

/-- When `remSeq s lam = []`, `generalInvolution` coincides with `constOneInvolution`. -/
theorem generalInvolution_eq_constOneInvolution {s : ℕ} (hs : 0 < s) {n : ℕ}
    (lam : Nat.Partition n) (hrem : remSeq s lam = []) :
    generalInvolution hs lam = constOneInvolution s lam hrem :=
  (generalInvolution_eq_strictInvolution hs lam (by simp [hrem])).trans
    (strictInvolution_eq_constOneInvolution hs lam hrem)

/-- At `s = 1`, `generalInvolution` specializes to ordinary partition conjugation. -/
@[simp, grind =]
theorem generalInvolution_one {n : ℕ} (lam : Nat.Partition n) :
    generalInvolution Nat.one_pos lam = lam.conjugate :=
  (generalInvolution_eq_strictInvolution Nat.one_pos lam (by simp)).trans
    (strictInvolution_one lam)

/-! ### Symmetry of Partition Counts, Bivariate Polynomials, and Generating Series -/

/-- Symmetry of refined partition counts: for any `0 < s`, `rem : List ℕ`, and `n, r, c : ℕ`, the
number of partitions $\lambda \vdash n$ with $\boldsymbol{\rho}_s(\lambda) = \mathrm{rem}$ and
$(r_s(\lambda), c_s(\lambda)) = (r, c)$ equals the number with
$(r_s(\lambda), c_s(\lambda)) = (c, r)$. -/
theorem card_partitions_with_remSeq_stats_symm {s : ℕ} (hs : 0 < s) (rem : List ℕ)
    (n r c : ℕ) :
    ((Finset.univ : Finset (Nat.Partition n)).filter
        fun lam ↦ remSeq s lam = rem ∧ partDivCount s lam = r ∧ sCellCount s lam = c).card =
      ((Finset.univ : Finset (Nat.Partition n)).filter
        fun lam ↦ remSeq s lam = rem ∧ partDivCount s lam = c ∧ sCellCount s lam = r).card := by
  refine Finset.card_bij (fun lam _ ↦ generalInvolution hs lam)
    (fun lam hlam ↦ ?_) (fun lam₁ _ lam₂ _ heq ↦ ?_) (fun μ hμ ↦ ?_)
  · rcases Finset.mem_filter.mp hlam with ⟨_, hrem, hr, hc⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (remSeq_generalInvolution hs lam).trans hrem,
      (partDivCount_generalInvolution hs lam).trans hc,
      (sCellCount_generalInvolution hs lam).trans hr⟩
  · have := congrArg (generalInvolution hs) heq
    rwa [generalInvolution_involutive, generalInvolution_involutive] at this
  · rcases Finset.mem_filter.mp hμ with ⟨_, hrem, hc, hr⟩
    refine ⟨generalInvolution hs μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (remSeq_generalInvolution hs μ).trans hrem,
      (partDivCount_generalInvolution hs μ).trans hr,
      (sCellCount_generalInvolution hs μ).trans hc⟩, generalInvolution_involutive hs μ⟩

/-- Symmetry of `partCount` in `r` and `c` for every `0 < s`. -/
theorem partCount_symm {s : ℕ} (hs : 0 < s) (rem : List ℕ) (n r c : ℕ) :
    partCount s rem n r c = partCount s rem n c r := by
  rw [partCount_def, partCount_def]
  exact card_partitions_with_remSeq_stats_symm hs rem n r c

/-- Refined bivariate polynomial symmetry over partitions of `n` with fixed remainder sequence
`rem`: $\sum_{\lambda \vdash n,\, \boldsymbol{\rho}_s(\lambda) = \mathrm{rem}}
R^{r_s(\lambda)} C^{c_s(\lambda)}$ is symmetric in $R$ and $C$. -/
theorem sum_partitions_with_remSeq_rc_pow_symm {s n : ℕ} (hs : 0 < s) (rem : List ℕ)
    {A : Type*} [CommSemiring A] (R C : A) :
    ∑ lam ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun lam ↦ remSeq s lam = rem),
        R ^ partDivCount s lam * C ^ sCellCount s lam =
      ∑ lam ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun lam ↦ remSeq s lam = rem),
        C ^ partDivCount s lam * R ^ sCellCount s lam := by
  refine Finset.sum_bij (fun lam _ ↦ generalInvolution hs lam)
    (fun lam hlam ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (remSeq_generalInvolution hs lam).trans (Finset.mem_filter.mp hlam).2⟩)
    (fun lam₁ _ lam₂ _ heq ↦ by
      have := congrArg (generalInvolution hs) heq
      rwa [generalInvolution_involutive, generalInvolution_involutive] at this)
    (fun μ hμ ↦ ⟨generalInvolution hs μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (remSeq_generalInvolution hs μ).trans (Finset.mem_filter.mp hμ).2⟩,
      generalInvolution_involutive hs μ⟩)
    (fun lam _ ↦ by
      rw [partDivCount_generalInvolution, sCellCount_generalInvolution, mul_comm])

/-- Full bivariate polynomial symmetry over all partitions of `n`:
$\sum_{\lambda \vdash n} R^{r_s(\lambda)} C^{c_s(\lambda)} =
\sum_{\lambda \vdash n} C^{r_s(\lambda)} R^{c_s(\lambda)}$ for `0 < s`. -/
theorem sum_partitions_rc_pow_symm {s n : ℕ} (hs : 0 < s) {A : Type*} [CommSemiring A]
    (R C : A) :
    ∑ lam : Nat.Partition n, R ^ partDivCount s lam * C ^ sCellCount s lam =
      ∑ lam : Nat.Partition n, C ^ partDivCount s lam * R ^ sCellCount s lam := by
  rw [← Equiv.sum_comp (generalInvolutionEquiv (n := n) hs)]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [generalInvolutionEquiv_apply, partDivCount_generalInvolution,
    sCellCount_generalInvolution, mul_comm]

/-- Symmetry of the `[R^r C^c]`-slice of `partSeries s rem A` in `r` and `c` for `0 < s`. -/
theorem coeffRC_partSeries_symm {s : ℕ} (hs : 0 < s) (rem : List ℕ) (r c : ℕ)
    (A : Type*) [Semiring A] :
    coeffRC r c (partSeries s rem A) = coeffRC c r (partSeries s rem A) := by
  ext n
  simp [partCount_symm hs]

/-- Symmetry of the `[R^r C^c]`-slice of `emptyPartSeries s A` in `r` and `c` for `0 < s`. -/
theorem coeffRC_emptyPartSeries_symm {s : ℕ} (hs : 0 < s) (r c : ℕ)
    (A : Type*) [Semiring A] :
    coeffRC r c (emptyPartSeries s A) = coeffRC c r (emptyPartSeries s A) := by
  ext n
  simp [partCount_symm hs]

/-- Involution on `MvPowerSeries (Fin 3) A` exchanging the variables $R = X_1$ and $C = X_2$ while
fixing $q = X_0$. -/
noncomputable def swapRC {A : Type*} [Semiring A] (F : MvPowerSeries (Fin 3) A) :
    MvPowerSeries (Fin 3) A :=
  mkMvSeries fun e ↦ MvPowerSeries.coeff (fin3Exp (e 0) (e 2) (e 1)) F

/-- Explicit unfolding of `swapRC`. -/
theorem swapRC_def {A : Type*} [Semiring A] (F : MvPowerSeries (Fin 3) A) :
    swapRC F = mkMvSeries fun e ↦ MvPowerSeries.coeff (fin3Exp (e 0) (e 2) (e 1)) F := by rfl

@[simp, grind =]
theorem coeff_swapRC {A : Type*} [Semiring A] (F : MvPowerSeries (Fin 3) A) (e : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff e (swapRC F) = MvPowerSeries.coeff (fin3Exp (e 0) (e 2) (e 1)) F := by
  rw [swapRC_def, coeff_mkMvSeries]

@[simp, grind =]
theorem coeffRC_swapRC (r c : ℕ) {A : Type*} [Semiring A] (F : MvPowerSeries (Fin 3) A) :
    coeffRC r c (swapRC F) = coeffRC c r F := by
  ext n
  simp

@[simp, grind =]
theorem swapRC_swapRC {A : Type*} [Semiring A] (F : MvPowerSeries (Fin 3) A) :
    swapRC (swapRC F) = F :=
  ext_coeffRC fun r c ↦ by simp

/-- For `0 < s`, `partSeries s rem A` is invariant under exchanging $R = X_1$ and $C = X_2$. -/
@[simp, grind =]
theorem swapRC_partSeries {s : ℕ} (hs : 0 < s) (rem : List ℕ) (A : Type*) [Semiring A] :
    swapRC (partSeries s rem A) = partSeries s rem A :=
  ext_coeffRC fun r c ↦ by rw [coeffRC_swapRC, coeffRC_partSeries_symm hs]

/-- For `0 < s`, `emptyPartSeries s A` is invariant under exchanging $R = X_1$ and $C = X_2$. -/
@[simp, grind =]
theorem swapRC_emptyPartSeries {s : ℕ} (hs : 0 < s) (A : Type*) [Semiring A] :
    swapRC (emptyPartSeries s A) = emptyPartSeries s A :=
  ext_coeffRC fun r c ↦ by rw [coeffRC_swapRC, coeffRC_emptyPartSeries_symm hs]

end Papers.arxiv_2407_16043

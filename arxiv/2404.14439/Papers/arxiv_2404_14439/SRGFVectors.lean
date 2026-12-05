module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amrita Acharyya,
   "Type B Set partitions, an analogue of restricted growth functions",
   arXiv:2404.14439 (v1), https://arxiv.org/abs/2404.14439v1.
   Original paper copyright (c) 2024 Amrita Acharyya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2404_14439.SignedRestrictedGrowth
public import Papers.arxiv_2404_14439.TypeBFoata

/-!
# Type B SRGF Inversion/Steingrímsson Vectors and Major Index

Formalizes the eight type B Wachs--White / Steingrímsson statistic vectors on signed restricted
growth functions ($lb_B, ls_B, rcb_B, lcb_B, rob_B, lob_B, rcs_B, lcs_B$), the SRGF major index
$\mathrm{maj}(w)$ via $lb_B$, $\mathrm{maj}(f(\pi)) = \mathrm{maj}(\pi)$, all eight statistic
matching identities under $f = \mathrm{toSRGF}$, literal-formula counterexamples, and all worked
examples from Section 3 of Amrita Acharyya, *"Type B Set partitions, an analogue of restricted
growth functions"* (`arXiv:2404.14439v1`, lines 466--514 and 527--601), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_14439.leftPosSet`, `rightPosSet`, `mem_leftPosSet_toSRGF_iff`,
  `mem_rightPosSet_toSRGF_iff`.
- `lbBVec`, `lbB`, `lbB_toSRGF`, `lbB_toSRGF_eq_rosB`, `majSRGF`, `majSRGF_toSRGF`, `lsBVec`,
  `lsB`, `lsB_toSRGF`, `rcbBVec`, `rcbB`, `rcbB_toSRGF`, `lcbBVec`, `lcbB`, `lcbB_toSRGF`,
  `robBVec`, `robB`, `robB_toSRGF`, `lobBVec`, `lobB`, `lobB_toSRGF`, `rcsBVec`, `rcsB`,
  `rcsB_toSRGF`, `lcsBVec`, `lcsB`, `lcsB_toSRGF`.

## Source correspondence

Source file: `main.tex` (`arXiv:2404.14439v1`, lines 466--514,
527--601):
- $lb_B$, SRGF major index $\mathrm{maj}(f(\pi)) = \mathrm{maj}(\pi)$, and $ls_B$ (Definitions
  24, 26, 29 and Theorem 28, lines 468--514): `lbBVec`, `lbB_toSRGF`, `majSRGF`, `majSRGF_toSRGF`,
  `lsBVec`, `lsB_toSRGF`.
- Six remaining SRGF vectors ($rcb_B, lcb_B, rob_B, lob_B, rcs_B, lcs_B$) and examples (Definitions
  32, 34, 36, 38, 40, 42, lines 528--601): `rcbB_toSRGF`, `lcbB_toSRGF`, `robB_toSRGF`,
  `lobB_toSRGF`, `rcsB_toSRGF`, `lcsB_toSRGF`, `benchmarkPartition8_*`, `benchmarkPartition9_*`,
  `examplePartition1_rcsB`.

## Formalization notes

- **Definition 26 (lines 486--492, `maj(w)` literal formula)**: Flat index summation at `00` pairs
  and left-of-pair $\bar{j}j$ evaluates to $3 \ne 10$ on `benchmarkPartition8`
  (`benchmarkPartition8_majSRGFLiteral_ne`).
- **Example 33 (lines 538--539, $rcb_B$ example)**: The printed partition duplicates $8\bar{8}$
  inside $S_0$, and the printed vector `0080608700402000210` merges each `(4, 4)` contribution at
  the two `00` pairs into `(0, 8)` (`benchmarkPartition9_rcbB`,
  `benchmarkPartition9_rcbB_paperVec_ne`).
- **Definition 40 (lines 580--587, `rcs_B` literal formula)**: Uses $l - m$ on `leftPosSet` rather
  than `leftPosSet \ rightPosSet`, producing `0 ≠ 2` on `0 2 -2 / -1 / 1`
  (`rcsLiteralCounterexample_ne`) and `-3 ≠ 5` at position `13` of `examplePartition1`
  (`examplePartition1_rcsBVecLiteral_ne`).
- **Definition 42 (lines 591--599, `lcs_B` literal formula)**: Requires a repeated $\bar{1}1$ before
  awarding $1$ to the rightmost $1$, giving `0 ≠ 1` on `0 / -1 / 1` (`lcsLiteralCounterexample_ne`).
-/

@[expose] public section

namespace Papers.arxiv_2404_14439
open scoped Finset

/-! ### 1. Pair-Indexed Vector Builder, Distinct-Magnitude Sets, and Master Sum Bridges -/

/-- Build a length `2 * n + 1` vector with `0` at `0`, `oddFn r` at `2 * r + 1`, and `evenFn r`
at `2 * r + 2`. -/
def mkPairVec {n : ℕ} {α : Type*} [Zero α] (oddFn evenFn : Fin n → α) (p : Fin (2 * n + 1)) : α :=
  if hp0 : p.1 = 0 then 0
  else if p.1 % 2 = 1 then oddFn ⟨(p.1 - 1) / 2, by omega⟩ else evenFn ⟨(p.1 - 1) / 2, by omega⟩
lemma mkPairVec_def {n : ℕ} {α : Type*} [Zero α] (oddFn evenFn : Fin n → α)
    (p : Fin (2 * n + 1)) : mkPairVec oddFn evenFn p = if hp0 : p.1 = 0 then 0
      else if p.1 % 2 = 1 then oddFn ⟨(p.1 - 1) / 2, by omega⟩
      else evenFn ⟨(p.1 - 1) / 2, by omega⟩ := rfl
@[simp, grind =] lemma mkPairVec_zero {n : ℕ} {α : Type*} [Zero α] (oddFn evenFn : Fin n → α) :
    mkPairVec oddFn evenFn 0 = 0 := rfl
@[simp, grind =] lemma mkPairVec_odd {n : ℕ} {α : Type*} [Zero α] (oddFn evenFn : Fin n → α)
    (r : Fin n) : mkPairVec oddFn evenFn ⟨2 * r.1 + 1, by omega⟩ = oddFn r := by
  dsimp only [mkPairVec]; rw [dite_eq_right (fun h ↦ by omega), ite_eq_left_iff.mpr (by omega)]
  congr 1; ext; dsimp; omega
@[simp, grind =] lemma mkPairVec_even {n : ℕ} {α : Type*} [Zero α] (oddFn evenFn : Fin n → α)
    (r : Fin n) : mkPairVec oddFn evenFn ⟨2 * r.1 + 2, by omega⟩ = evenFn r := by
  dsimp only [mkPairVec]; rw [dite_eq_right (fun h ↦ by omega), ite_eq_right_iff.mpr (by omega)]
  congr 1; ext; dsimp; omega

private lemma sum_fin_two_mul_add_one {m : ℕ} {α : Type*} [AddCommMonoid α]
    (g : Fin (2 * m + 1) → α) : (∑ p : Fin (2 * m + 1), g p) =
      g 0 + ∑ r : Fin m, (g ⟨2 * r.1 + 1, by omega⟩ + g ⟨2 * r.1 + 2, by omega⟩) := by
  let fOdd : Fin m ↪ Fin (2 * m + 1) :=
    ⟨fun r ↦ ⟨2 * r.1 + 1, by omega⟩, fun a b h ↦ Fin.ext (by simp [Fin.ext_iff] at h; omega)⟩
  let fEven : Fin m ↪ Fin (2 * m + 1) :=
    ⟨fun r ↦ ⟨2 * r.1 + 2, by omega⟩, fun a b h ↦ Fin.ext (by simp [Fin.ext_iff] at h; omega)⟩
  have huniv : (Finset.univ : Finset (Fin (2 * m + 1))) =
      insert 0 (Finset.univ.map fOdd ∪ Finset.univ.map fEven) := by
    ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
      true_and, true_iff]
    rcases Nat.eq_zero_or_pos p.1 with h0 | hpos; · exact Or.inl (Fin.ext h0)
    rcases Nat.mod_two_eq_zero_or_one p.1 with hm | hm
    · exact Or.inr (Or.inr ⟨⟨(p.1 - 1) / 2, by omega⟩,
        Fin.ext (by change 2 * ((p.1 - 1) / 2) + 2 = p.1; omega)⟩)
    · exact Or.inr (Or.inl ⟨⟨(p.1 - 1) / 2, by omega⟩,
        Fin.ext (by change 2 * ((p.1 - 1) / 2) + 1 = p.1; omega)⟩)
  have h0 : (0 : Fin (2 * m + 1)) ∉ Finset.univ.map fOdd ∪ Finset.univ.map fEven := by
    intro hmem; rcases Finset.mem_union.mp hmem with h1 | h2 <;>
      { obtain ⟨r, _, hr⟩ := Finset.mem_map.mp ‹_›
        have hv := congrArg Fin.val hr; change 2 * r.1 + _ = 0 at hv; omega }
  have hdisj : Disjoint (Finset.univ.map fOdd) (Finset.univ.map fEven) := by
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hp1; obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hp2
    have heq : 2 * a.1 + 1 = 2 * b.1 + 2 := (congrArg Fin.val ha).trans (congrArg Fin.val hb).symm
    omega
  rw [huniv, Finset.sum_insert h0, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map,
    ← Finset.sum_add_distrib]; rfl

private lemma sum_mkPairVec {n : ℕ} {α : Type*} [AddCommMonoid α] (oddFn evenFn : Fin n → α) :
    (∑ p : Fin (2 * n + 1), mkPairVec oddFn evenFn p) = ∑ r : Fin n, (oddFn r + evenFn r) := by
  rw [sum_fin_two_mul_add_one, mkPairVec_zero, zero_add]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [mkPairVec_odd, mkPairVec_even]

private lemma sum_ite_const {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] (c : ℕ) :
    (∑ q : ι, if P q then c else 0) = c * #(Finset.univ.filter P) := by
  rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]

/-- Distinct positive absolute pair values occurring strictly to the left of pair `r` in `w`. -/
def leftPosSet {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n) : Finset ℕ :=
  ((Finset.Iio r).image fun p ↦ (w.pairVal p).natAbs).filter (0 < ·)
lemma leftPosSet_def {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n) :
    leftPosSet w r = ((Finset.Iio r).image fun p ↦ (w.pairVal p).natAbs).filter (0 < ·) := rfl
@[simp, grind =] lemma mem_leftPosSet_iff {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n)
    (m : ℕ) : m ∈ leftPosSet w r ↔ 0 < m ∧ ∃ p : Fin n, p < r ∧ (w.pairVal p).natAbs = m := by
  simp only [leftPosSet_def, Finset.mem_filter, Finset.mem_image, Finset.mem_Iio, and_comm]

/-- Distinct positive absolute pair values occurring strictly to the right of pair `r` in `w`. -/
def rightPosSet {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n) : Finset ℕ :=
  ((Finset.Ioi r).image fun p ↦ (w.pairVal p).natAbs).filter (0 < ·)
lemma rightPosSet_def {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n) :
    rightPosSet w r = ((Finset.Ioi r).image fun p ↦ (w.pairVal p).natAbs).filter (0 < ·) := rfl
@[simp, grind =] lemma mem_rightPosSet_iff {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n)
    (m : ℕ) : m ∈ rightPosSet w r ↔ 0 < m ∧ ∃ p : Fin n, r < p ∧ (w.pairVal p).natAbs = m := by
  simp only [rightPosSet_def, Finset.mem_filter, Finset.mem_image, Finset.mem_Ioi, and_comm]

private lemma minAbs_even_le_of_mem_pair {n k : ℕ} (ρ : StandardSignedPartition n k) (r : Fin n)
    (p : Fin k) (hp : ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 1, by omega⟩ ∨
      ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 2, by omega⟩) :
    ρ.minAbs ⟨2 * p.1 + 2, by omega⟩ ≤ r.1 + 1 := by
  rcases hp with h1 | h2
  · have h := ρ.minAbs_le_natAbs_of_mem h1; rw [← ρ.minAbs_pair_even p] at h
    change ρ.minAbs ⟨2 * p.1 + 2, by omega⟩ ≤ ((r.1 : ℤ) + 1).natAbs at h; omega
  · have h := ρ.minAbs_le_natAbs_of_mem h2
    change ρ.minAbs ⟨2 * p.1 + 2, by omega⟩ ≤ ((r.1 : ℤ) + 1).natAbs at h; omega

private lemma le_maxAbs_even_of_mem_pair {n k : ℕ} (ρ : StandardSignedPartition n k) (r : Fin n)
    (p : Fin k) (hp : ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 1, by omega⟩ ∨
      ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 2, by omega⟩) :
    r.1 + 1 ≤ ρ.maxAbs ⟨2 * p.1 + 2, by omega⟩ := by
  rcases hp with h1 | h2
  · have h := ρ.natAbs_le_maxAbs_of_mem h1; rw [← ρ.maxAbs_pair_even p] at h
    change ((r.1 : ℤ) + 1).natAbs ≤ ρ.maxAbs ⟨2 * p.1 + 2, by omega⟩ at h; omega
  · have h := ρ.natAbs_le_maxAbs_of_mem h2
    change ((r.1 : ℤ) + 1).natAbs ≤ ρ.maxAbs ⟨2 * p.1 + 2, by omega⟩ at h; omega

/-- Bridge equivalence: $j + 1 \in \mathrm{leftPosSet}(f(\rho), r)$ iff $m_{2j+2}(\rho) < r + 1$.
-/
theorem mem_leftPosSet_toSRGF_iff {n k : ℕ} (ρ : StandardSignedPartition n k) (r : Fin n)
    (j : Fin k) :
    j.1 + 1 ∈ leftPosSet (toSRGF ρ).val r ↔ ρ.minAbs ⟨2 * j.1 + 2, by omega⟩ < r.1 + 1 := by
  rw [mem_leftPosSet_iff]; refine ⟨fun ⟨_, p, hpr, hp⟩ ↦ ?_, fun hlt ↦ ⟨by omega, ?_⟩⟩
  · have hpr' := Fin.lt_def.mp hpr
    have hle := minAbs_even_le_of_mem_pair ρ p j ((toSRGF_pairVal_natAbs_eq_iff ρ p j).mp hp); omega
  · let m := ρ.minAbs ⟨2 * j.1 + 2, by omega⟩
    have hm_pos : 0 < m := ρ.minAbs_pos_of_ne_zero (by simp [Fin.ext_iff])
    have hm_le : m ≤ n := ρ.minAbs_le ⟨2 * j.1 + 2, by omega⟩
    let p : Fin n := ⟨m - 1, by omega⟩
    have hmem : ((p.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * j.1 + 2, by omega⟩ := by
      rw [show ((p.1 : ℤ) + 1) = (m : ℤ) by dsimp [p]; omega]; exact ρ.minAbs_mem_even j
    exact ⟨p, Fin.lt_def.mpr (by dsimp [p]; omega),
      (toSRGF_pairVal_natAbs_eq_iff ρ p j).mpr (Or.inr hmem)⟩

/-- Bridge equivalence: $j + 1 \in \mathrm{rightPosSet}(f(\rho), r)$ iff $r + 1 < M_{2j+2}(\rho)$.
-/
theorem mem_rightPosSet_toSRGF_iff {n k : ℕ} (ρ : StandardSignedPartition n k) (r : Fin n)
    (j : Fin k) :
    j.1 + 1 ∈ rightPosSet (toSRGF ρ).val r ↔ r.1 + 1 < ρ.maxAbs ⟨2 * j.1 + 2, by omega⟩ := by
  rw [mem_rightPosSet_iff]; refine ⟨fun ⟨_, p, hrp, hp⟩ ↦ ?_, fun hlt ↦ ⟨by omega, ?_⟩⟩
  · have hrp' := Fin.lt_def.mp hrp
    have hle := le_maxAbs_even_of_mem_pair ρ p j ((toSRGF_pairVal_natAbs_eq_iff ρ p j).mp hp); omega
  · let M := ρ.maxAbs ⟨2 * j.1 + 2, by omega⟩
    have hM_le : M ≤ n := ρ.maxAbs_le ⟨2 * j.1 + 2, by omega⟩
    obtain ⟨x, hxmem, hxabs⟩ := ρ.exists_mem_natAbs_eq_maxAbs ⟨2 * j.1 + 2, by omega⟩
    let p : Fin n := ⟨M - 1, by omega⟩
    refine ⟨p, Fin.lt_def.mpr (by dsimp [p]; omega),
      (toSRGF_pairVal_natAbs_eq_iff ρ p j).mpr ?_⟩
    rcases Int.natAbs_eq x with hxpos | hxneg
    · exact Or.inr (by rwa [show ((p.1 : ℤ) + 1) = x by dsimp [p]; omega])
    · refine Or.inl ?_; rw [show ((p.1 : ℤ) + 1) = -x by dsimp [p]; omega]
      exact (ρ.mem_pair_even_iff_neg_mem_odd j x).mp hxmem

private lemma bounds_leftPosSet {n k : ℕ} (ρ : StandardSignedPartition n k) (r : Fin n) (m : ℕ)
    (hm : m ∈ leftPosSet (toSRGF ρ).val r) : 1 ≤ m ∧ m ≤ k := by
  obtain ⟨hpos, p, _, rfl⟩ := (mem_leftPosSet_iff _ _ _).mp hm
  exact ⟨hpos, ((toSRGF ρ).val.pairVal_natAbs_le_maxLetter p).trans_eq (toSRGF ρ).maxLetter_eq⟩
private lemma bounds_rightPosSet {n k : ℕ} (ρ : StandardSignedPartition n k) (r : Fin n) (m : ℕ)
    (hm : m ∈ rightPosSet (toSRGF ρ).val r) : 1 ≤ m ∧ m ≤ k := by
  obtain ⟨hpos, p, _, rfl⟩ := (mem_rightPosSet_iff _ _ _).mp hm
  exact ⟨hpos, ((toSRGF ρ).val.pairVal_natAbs_le_maxLetter p).trans_eq (toSRGF ρ).maxLetter_eq⟩
private lemma card_eq_card_filter_fin {k : ℕ} (S : Finset ℕ) (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ k) :
    #S = #(Finset.univ.filter fun q : Fin k ↦ q.1 + 1 ∈ S) := by
  symm; refine Finset.card_nbij (fun q : Fin k ↦ q.1 + 1) (fun q hq ↦ (Finset.mem_filter.mp hq).2)
    (fun a _ b _ (hab : a.1 + 1 = b.1 + 1) ↦ Fin.ext (by omega)) fun m hm ↦ ?_
  obtain ⟨hm1, hmk⟩ := hS m (Finset.mem_coe.mp hm)
  have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel hm1
  exact ⟨⟨m - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by change (m - 1) + 1 ∈ S; rwa [hm_eq]⟩), hm_eq⟩
private lemma card_filter_fin_eq {k : ℕ} (S : Finset ℕ) (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ k)
    (R : ℕ → Prop) [DecidablePred R] :
    #(S.filter R) = #(Finset.univ.filter fun q : Fin k ↦ R (q.1 + 1) ∧ q.1 + 1 ∈ S) := by
  rw [card_eq_card_filter_fin _ (fun m hm ↦ hS m (Finset.mem_filter.mp hm).1)]
  congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
private lemma notMem_of_mem_of_ne {n k : ℕ} (ρ : StandardSignedPartition n k) {s : ℤ}
    {i j : Fin (2 * k + 1)} (hi : s ∈ ρ.blocks i) (hij : i.1 ≠ j.1) : s ∉ ρ.blocks j :=
  Finset.disjoint_left.mp (ρ.pairwiseDisjoint fun h ↦ hij (congrArg Fin.val h)) hi
private lemma notMem_pair_of_ne {n k : ℕ} (ρ : StandardSignedPartition n k) (r : Fin n)
    {p q : Fin k} (hpq : p ≠ q) (hp : ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 1, by omega⟩ ∨
      ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 2, by omega⟩) :
    ((r.1 : ℤ) + 1) ∉ ρ.blocks ⟨2 * q.1 + 1, by omega⟩ ∧
      ((r.1 : ℤ) + 1) ∉ ρ.blocks ⟨2 * q.1 + 2, by omega⟩ := by
  have hne : p.1 ≠ q.1 := fun h ↦ hpq (Fin.ext h)
  rcases hp with hp1 | hp2
  · exact ⟨notMem_of_mem_of_ne ρ hp1 (by dsimp; omega),
      notMem_of_mem_of_ne ρ hp1 (by dsimp; omega)⟩
  · exact ⟨notMem_of_mem_of_ne ρ hp2 (by dsimp; omega),
      notMem_of_mem_of_ne ρ hp2 (by dsimp; omega)⟩
private lemma minAbs_ne_of_notMem_pair {n k : ℕ} (ρ : StandardSignedPartition n k) (r : Fin n)
    (q : Fin k) (h2 : ((r.1 : ℤ) + 1) ∉ ρ.blocks ⟨2 * q.1 + 2, by omega⟩) :
    ρ.minAbs ⟨2 * q.1 + 2, by omega⟩ ≠ r.1 + 1 := fun heq ↦
  h2 (by rw [show ((r.1 : ℤ) + 1) = (ρ.minAbs ⟨2 * q.1 + 2, by omega⟩ : ℤ) by omega]
         exact ρ.minAbs_mem_even q)
private lemma maxAbs_ne_of_notMem_pair {n k : ℕ} (ρ : StandardSignedPartition n k) (r : Fin n)
    (q : Fin k) (h1 : ((r.1 : ℤ) + 1) ∉ ρ.blocks ⟨2 * q.1 + 1, by omega⟩)
    (h2 : ((r.1 : ℤ) + 1) ∉ ρ.blocks ⟨2 * q.1 + 2, by omega⟩) :
    ρ.maxAbs ⟨2 * q.1 + 2, by omega⟩ ≠ r.1 + 1 := by
  intro heq; obtain ⟨x, hxmem, hxabs⟩ := ρ.exists_mem_natAbs_eq_maxAbs ⟨2 * q.1 + 2, by omega⟩
  rcases Int.natAbs_eq x with hxpos | hxneg
  · exact h2 (by rwa [show ((r.1 : ℤ) + 1) = x by omega])
  · exact h1 (by rw [show ((r.1 : ℤ) + 1) = -x by omega]
                 exact (ρ.mem_pair_even_iff_neg_mem_odd q x).mp hxmem)
private lemma minAbs_le_iff_mem_leftPosSet {n k : ℕ} (ρ : StandardSignedPartition n k) (r : Fin n)
    (q : Fin k) (h2 : ((r.1 : ℤ) + 1) ∉ ρ.blocks ⟨2 * q.1 + 2, by omega⟩) :
    ρ.minAbs ⟨2 * q.1 + 2, by omega⟩ ≤ r.1 + 1 ↔ q.1 + 1 ∈ leftPosSet (toSRGF ρ).val r := by
  rw [mem_leftPosSet_toSRGF_iff]; have := minAbs_ne_of_notMem_pair ρ r q h2; omega
private lemma le_maxAbs_iff_mem_rightPosSet {n k : ℕ} (ρ : StandardSignedPartition n k) (r : Fin n)
    (q : Fin k) (h1 : ((r.1 : ℤ) + 1) ∉ ρ.blocks ⟨2 * q.1 + 1, by omega⟩)
    (h2 : ((r.1 : ℤ) + 1) ∉ ρ.blocks ⟨2 * q.1 + 2, by omega⟩) :
    r.1 + 1 ≤ ρ.maxAbs ⟨2 * q.1 + 2, by omega⟩ ↔ q.1 + 1 ∈ rightPosSet (toSRGF ρ).val r := by
  rw [mem_rightPosSet_toSRGF_iff]; have := maxAbs_ne_of_notMem_pair ρ r q h1 h2; omega
private lemma le_minAbs_iff_mem_sdiff {n k : ℕ} (ρ : StandardSignedPartition n k) (r : Fin n)
    (q : Fin k) (h2 : ((r.1 : ℤ) + 1) ∉ ρ.blocks ⟨2 * q.1 + 2, by omega⟩) :
    r.1 + 1 ≤ ρ.minAbs ⟨2 * q.1 + 2, by omega⟩ ↔
      q.1 + 1 ∈ rightPosSet (toSRGF ρ).val r \ leftPosSet (toSRGF ρ).val r := by
  rw [Finset.mem_sdiff, mem_rightPosSet_toSRGF_iff, mem_leftPosSet_toSRGF_iff]
  have := ρ.minAbs_le_maxAbs ⟨2 * q.1 + 2, by omega⟩
  have := minAbs_ne_of_notMem_pair ρ r q h2; omega
private lemma maxAbs_le_iff_mem_sdiff {n k : ℕ} (ρ : StandardSignedPartition n k) (r : Fin n)
    (q : Fin k) (h1 : ((r.1 : ℤ) + 1) ∉ ρ.blocks ⟨2 * q.1 + 1, by omega⟩)
    (h2 : ((r.1 : ℤ) + 1) ∉ ρ.blocks ⟨2 * q.1 + 2, by omega⟩) :
    ρ.maxAbs ⟨2 * q.1 + 2, by omega⟩ ≤ r.1 + 1 ↔
      q.1 + 1 ∈ leftPosSet (toSRGF ρ).val r \ rightPosSet (toSRGF ρ).val r := by
  rw [Finset.mem_sdiff, mem_leftPosSet_toSRGF_iff, mem_rightPosSet_toSRGF_iff]
  have := ρ.minAbs_le_maxAbs ⟨2 * q.1 + 2, by omega⟩
  have := maxAbs_ne_of_notMem_pair ρ r q h1 h2; omega

private lemma toSRGF_pairVal_cases {n k : ℕ} (ρ : StandardSignedPartition n k) (r : Fin n)
    {P : Prop}
    (hzero : (toSRGF ρ).val.pairVal r = 0 → ((r.1 : ℤ) + 1) ∈ ρ.blocks 0 →
      ρ.blockOf ((r.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange r) = 0 → P)
    (hpos : ∀ p : Fin k, 0 < (toSRGF ρ).val.pairVal r →
      (toSRGF ρ).val.pairVal r = (p.1 : ℤ) + 1 → ((toSRGF ρ).val.pairVal r).natAbs = p.1 + 1 →
      ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 1, by omega⟩ →
      ρ.blockOf ((r.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange r) = ⟨2 * p.1 + 1, by omega⟩ → P)
    (hneg : ∀ p : Fin k, (toSRGF ρ).val.pairVal r < 0 →
      (toSRGF ρ).val.pairVal r = -((p.1 : ℤ) + 1) → ((toSRGF ρ).val.pairVal r).natAbs = p.1 + 1 →
      ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 2, by omega⟩ →
      ρ.blockOf ((r.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange r) = ⟨2 * p.1 + 2, by omega⟩ → P) :
    P := by
  have hcast : ((r.1 + 1 : ℕ) : ℤ) = (r.1 : ℤ) + 1 := by omega
  have hbds := ((toSRGF ρ).val.pairVal_natAbs_le_maxLetter r).trans_eq (toSRGF ρ).maxLetter_eq
  rcases lt_trichotomy ((toSRGF ρ).val.pairVal r) 0 with hlt | ha0 | hgt
  · let p : Fin k := ⟨((toSRGF ρ).val.pairVal r).natAbs - 1, by omega⟩
    have hp : p.1 = ((toSRGF ρ).val.pairVal r).natAbs - 1 := rfl
    have ha : (toSRGF ρ).val.pairVal r = -((p.1 : ℤ) + 1) := by omega
    have hm := (toSRGF_pairVal_eq_neg_iff ρ r p).mp ha
    exact hneg p hlt ha (by omega) hm ((ρ.blockOf_eq_iff _).mpr (hcast ▸ hm))
  · have hm := (toSRGF_pairVal_eq_zero_iff ρ r).mp ha0
    exact hzero ha0 hm ((ρ.blockOf_eq_iff _).mpr (hcast ▸ hm))
  · let p : Fin k := ⟨((toSRGF ρ).val.pairVal r).natAbs - 1, by omega⟩
    have hp : p.1 = ((toSRGF ρ).val.pairVal r).natAbs - 1 := rfl
    have ha : (toSRGF ρ).val.pairVal r = (p.1 : ℤ) + 1 := by omega
    have hm := (toSRGF_pairVal_eq_pos_iff ρ r p).mp ha
    exact hpos p hgt ha (by omega) hm ((ρ.blockOf_eq_iff _).mpr (hcast ▸ hm))

private lemma sum_blocks_filter_pos_eq {n k : ℕ} (π : OrderedSignedPartition n k)
    (B : Finset (Fin (2 * k + 1))) (P : ℤ → Prop) [DecidablePred P] (hP : ∀ s : ℤ, P s → 0 < s) :
    (∑ i ∈ B, #((π.blocks i).filter P)) = ∑ r : Fin n,
      if π.blockOf ((r.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange r) ∈ B ∧ P ((r.1 : ℤ) + 1)
      then 1 else 0 := by
  have hdisj : (B : Set (Fin (2 * k + 1))).PairwiseDisjoint fun i ↦ (π.blocks i).filter P :=
    fun i _ j _ hij ↦ Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (π.pairwiseDisjoint hij)
  rw [← Finset.card_biUnion hdisj, sum_ite_const, one_mul]; symm
  refine Finset.card_nbij (fun r : Fin n ↦ (r.1 : ℤ) + 1) (fun r hr ↦ ?_)
    (fun a _ b _ (hab : (a.1 : ℤ) + 1 = (b.1 : ℤ) + 1) ↦ Fin.ext (by omega)) (fun s hs ↦ ?_)
  · rcases (Finset.mem_filter.mp hr).2 with ⟨hb, hpr⟩
    refine Finset.mem_biUnion.mpr ⟨π.blockOf ((r.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange r),
      hb, Finset.mem_filter.mpr ⟨by simp [Nat.cast_add, Nat.cast_one], hpr⟩⟩
  · rw [Finset.mem_coe, Finset.mem_biUnion] at hs; obtain ⟨i, hiB, hsi⟩ := hs
    rcases Finset.mem_filter.mp hsi with ⟨hmem, hPs⟩
    have hspos := hP s hPs; have hsn := natAbs_le_of_mem_signedRange (π.subset_signedRange i hmem)
    let r : Fin n := ⟨s.natAbs - 1, by omega⟩
    have hrs : (r.1 : ℤ) + 1 = s := by dsimp [r]; omega
    have hrs' : ((r.1 + 1 : ℕ) : ℤ) = s := by dsimp [r]; omega
    have hblk : π.blockOf ((r.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange r) = i :=
      (π.blockOf_eq_iff _).mpr (hrs' ▸ hmem)
    exact ⟨r, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ r,
      hblk ▸ hiB, hrs ▸ hPs⟩), hrs⟩

private lemma pair_double_sum_eq {n k : ℕ} (ρ : StandardSignedPartition n k)
    (B : Fin (2 * k + 1) → Finset (Fin (2 * k + 1)))
    (P : Fin (2 * k + 1) → ℤ → Prop) [∀ j s, Decidable (P j s)]
    (Q : Fin k → Fin n → Prop) [∀ q r, Decidable (Q q r)]
    (hpos : ∀ j : Fin (2 * k + 1), j ≠ 0 → ∀ s : ℤ, P j s → 0 < s)
    (hodd : ∀ (q : Fin k) (r : Fin n), P ⟨2 * q.1 + 1, by omega⟩ ((r.1 : ℤ) + 1) ↔ Q q r)
    (heven : ∀ (q : Fin k) (r : Fin n), P ⟨2 * q.1 + 2, by omega⟩ ((r.1 : ℤ) + 1) ↔ Q q r) :
    (∑ q : Fin k, ((∑ i ∈ B ⟨2 * q.1 + 1, by omega⟩,
          #((ρ.blocks i).filter (P ⟨2 * q.1 + 1, by omega⟩))) +
        (∑ i ∈ B ⟨2 * q.1 + 2, by omega⟩,
          #((ρ.blocks i).filter (P ⟨2 * q.1 + 2, by omega⟩))))) =
      ∑ r : Fin n, ∑ q : Fin k,
        ((if ρ.blockOf ((r.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange r) ∈
              B ⟨2 * q.1 + 1, by omega⟩ ∧ Q q r then 1 else 0) +
          (if ρ.blockOf ((r.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange r) ∈
              B ⟨2 * q.1 + 2, by omega⟩ ∧ Q q r then 1 else 0)) := by
  rw [← Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [sum_blocks_filter_pos_eq ρ.toOrderedSignedPartition _ _ (hpos _ (by simp [Fin.ext_iff])),
    sum_blocks_filter_pos_eq ρ.toOrderedSignedPartition _ _ (hpos _ (by simp [Fin.ext_iff])),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by simp only [hodd q r, heven q r]

private lemma sum_pair_both_iff {k : ℕ} {P₁ P₂ R : Fin k → Prop}
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred R]
    (h1 : ∀ q, P₁ q ↔ R q) (h2 : ∀ q, P₂ q ↔ R q) :
    (∑ q : Fin k, ((if P₁ q then 1 else 0) + (if P₂ q then 1 else 0))) =
      2 * #(Finset.univ.filter R) := by
  rw [← sum_ite_const _ 2]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [h1 q, h2 q]; split_ifs <;> rfl

private lemma sum_pair_split_iff {k : ℕ} (p : Fin k) {P₁ P₂ : Fin k → Prop} (Q R : Fin k → Prop)
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred Q] [DecidablePred R]
    (hp : ((if P₁ p then 1 else 0) + (if P₂ p then 1 else 0)) = if Q p then 1 else 0)
    (hr0 : ¬ R p) (hne : ∀ q, q.1 ≠ p.1 → (P₁ q ↔ R q) ∧ (P₂ q ↔ R q)) :
    (∑ q : Fin k, ((if P₁ q then 1 else 0) + (if P₂ q then 1 else 0))) =
      (if Q p then 1 else 0) + 2 * #(Finset.univ.filter R) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← sum_ite_const _ 2,
    ← Finset.add_sum_erase _ (fun q : Fin k ↦ if R q then 2 else 0) (Finset.mem_univ p), hp]
  simp only [hr0, ↓reduceIte, zero_add]; congr 1; refine Finset.sum_congr rfl fun q hq ↦ ?_
  obtain ⟨h1, h2⟩ := hne q fun h ↦ (Finset.mem_erase.mp hq).1 (Fin.ext h)
  simp only [h1, h2]; split_ifs <;> rfl

private lemma rightStat_set_eq {n k : ℕ} (ρ : StandardSignedPartition n k)
    (P : Fin (2 * k + 1) → ℤ → Prop) [∀ j s, Decidable (P j s)]
    (Q : Fin k → Fin n → Prop) [∀ q r, Decidable (Q q r)]
    (S : Fin n → Finset ℕ) (F : Fin n → ℕ)
    (hpos : ∀ j : Fin (2 * k + 1), j ≠ 0 → ∀ s : ℤ, P j s → 0 < s)
    (hodd : ∀ (q : Fin k) (r : Fin n), P ⟨2 * q.1 + 1, by omega⟩ ((r.1 : ℤ) + 1) ↔ Q q r)
    (heven : ∀ (q : Fin k) (r : Fin n), P ⟨2 * q.1 + 2, by omega⟩ ((r.1 : ℤ) + 1) ↔ Q q r)
    (hbds : ∀ (r : Fin n) (m : ℕ), m ∈ S r → 1 ≤ m ∧ m ≤ k)
    (hiff : ∀ (q : Fin k) (r : Fin n),
      ((r.1 : ℤ) + 1) ∉ ρ.blocks ⟨2 * q.1 + 1, by omega⟩ →
      ((r.1 : ℤ) + 1) ∉ ρ.blocks ⟨2 * q.1 + 2, by omega⟩ → (Q q r ↔ q.1 + 1 ∈ S r))
    (hf0 : ∀ r, (toSRGF ρ).val.pairVal r = 0 → F r = 2 * #(S r))
    (hfpos : ∀ r (p : Fin k), 0 < (toSRGF ρ).val.pairVal r →
      (toSRGF ρ).val.pairVal r = (p.1 : ℤ) + 1 → ((toSRGF ρ).val.pairVal r).natAbs = p.1 + 1 →
      ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 1, by omega⟩ →
      F r = (if Q p r then 1 else 0) + 2 * #((S r).filter (p.1 + 1 < ·)))
    (hfneg : ∀ r (p : Fin k), (toSRGF ρ).val.pairVal r < 0 →
      (toSRGF ρ).val.pairVal r = -((p.1 : ℤ) + 1) → ((toSRGF ρ).val.pairVal r).natAbs = p.1 + 1 →
      F r = 2 * #((S r).filter (p.1 + 1 < ·))) :
    (∑ j : Fin (2 * k + 1), ∑ i ∈ Finset.Iio j, #((ρ.blocks i).filter (P j))) =
      ∑ r : Fin n, F r := by
  rw [sum_fin_two_mul_add_one, show (∑ i ∈ Finset.Iio (0 : Fin (2 * k + 1)),
      #((ρ.blocks i).filter (P 0))) = 0 by simp, zero_add,
    pair_double_sum_eq ρ Finset.Iio P Q hpos hodd heven]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Finset.mem_Iio]
  have hflt : ∀ p : Fin k,
      ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 1, by omega⟩ ∨
        ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 2, by omega⟩ →
      #(Finset.univ.filter fun q : Fin k ↦ p < q ∧ Q q r) = #((S r).filter (p.1 + 1 < ·)) := by
    intro p hp; rw [card_filter_fin_eq _ (hbds r)]; congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Nat.add_lt_add_iff_right]
    exact and_congr_right fun hpq ↦
      let hnm := notMem_pair_of_ne ρ r (ne_of_lt (Fin.lt_def.mpr hpq)) hp
      hiff q r hnm.1 hnm.2
  refine toSRGF_pairVal_cases ρ r ?_ ?_ ?_
  · intro ha0 hm0 hc0; rw [hf0 r ha0, hc0, card_eq_card_filter_fin _ (hbds r)]
    rw [sum_pair_both_iff (R := fun q ↦ Q q r)
      (fun q ↦ and_iff_right (Fin.lt_def.mpr (by change 0 < 2 * q.1 + 1; omega)))
      (fun q ↦ and_iff_right (Fin.lt_def.mpr (by change 0 < 2 * q.1 + 2; omega)))]
    congr 2; ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff q r (notMem_of_mem_of_ne ρ hm0 (by dsimp; omega))
      (notMem_of_mem_of_ne ρ hm0 (by dsimp; omega))
  · intro p hgt ha habs hm hc; rw [hc, hfpos r p hgt ha habs hm, ← hflt p (Or.inl hm)]
    refine sum_pair_split_iff p (fun q ↦ Q q r) (fun q ↦ p < q ∧ Q q r) ?_ (fun h ↦ lt_irrefl p h.1)
      fun q hqp ↦ ⟨?_, ?_⟩
    · have h2 : (⟨2 * p.1 + 1, by omega⟩ : Fin (2 * k + 1)) < ⟨2 * p.1 + 2, by omega⟩ :=
        Fin.lt_def.mpr (by change 2 * p.1 + 1 < 2 * p.1 + 2; omega)
      simp only [lt_irrefl, false_and, h2, true_and, ↓reduceIte, zero_add]
    · exact and_congr_left' (by rw [Fin.lt_def, Fin.lt_def]; dsimp; omega)
    · exact and_congr_left' (by rw [Fin.lt_def, Fin.lt_def]; dsimp; omega)
  · intro p hlt ha habs hm hc; rw [hc, hfneg r p hlt ha habs, ← hflt p (Or.inr hm)]
    exact sum_pair_both_iff
      (fun q ↦ and_congr_left' (by rw [Fin.lt_def, Fin.lt_def]; dsimp; omega))
      (fun q ↦ and_congr_left' (by rw [Fin.lt_def, Fin.lt_def]; dsimp; omega))

private lemma leftStat_toSRGF_eq {n k : ℕ} (ρ : StandardSignedPartition n k)
    (P : Fin (2 * k + 1) → ℤ → Prop) [∀ j s, Decidable (P j s)]
    (Q : Fin k → Fin n → Prop) [∀ q r, Decidable (Q q r)] (F : Fin n → ℕ)
    (hpos : ∀ j : Fin (2 * k + 1), j ≠ 0 → ∀ s : ℤ, P j s → 0 < s)
    (hodd : ∀ (q : Fin k) (r : Fin n), P ⟨2 * q.1 + 1, by omega⟩ ((r.1 : ℤ) + 1) ↔ Q q r)
    (heven : ∀ (q : Fin k) (r : Fin n), P ⟨2 * q.1 + 2, by omega⟩ ((r.1 : ℤ) + 1) ↔ Q q r)
    (hf0 : ∀ r, (toSRGF ρ).val.pairVal r = 0 → F r = 0)
    (hfpos : ∀ r (p : Fin k), 0 < (toSRGF ρ).val.pairVal r →
      (toSRGF ρ).val.pairVal r = (p.1 : ℤ) + 1 → ((toSRGF ρ).val.pairVal r).natAbs = p.1 + 1 →
      ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 1, by omega⟩ →
      F r = 2 * #(Finset.univ.filter fun q : Fin k ↦ q < p ∧ Q q r))
    (hfneg : ∀ r (p : Fin k), (toSRGF ρ).val.pairVal r < 0 →
      (toSRGF ρ).val.pairVal r = -((p.1 : ℤ) + 1) → ((toSRGF ρ).val.pairVal r).natAbs = p.1 + 1 →
      ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 2, by omega⟩ →
      F r = (if Q p r then 1 else 0) +
        2 * #(Finset.univ.filter fun q : Fin k ↦ q < p ∧ Q q r)) :
    (∑ j ∈ (Finset.univ : Finset (Fin (2 * k + 1))).filter (0 < ·.1),
        ∑ i ∈ Finset.Ioi j, #((ρ.blocks i).filter (P j))) =
      ∑ r : Fin n, F r := by
  rw [Finset.sum_filter, sum_fin_two_mul_add_one]
  simp only [Fin.val_zero, lt_irrefl, ↓reduceIte, zero_add]
  conv_lhs =>
    arg 2; ext q
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
  rw [pair_double_sum_eq ρ Finset.Ioi P Q hpos hodd heven]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Finset.mem_Ioi]; refine toSRGF_pairVal_cases ρ r ?_ ?_ ?_
  · intro ha0 _ hc0
    simp only [hc0, Fin.not_lt_zero, false_and, ↓reduceIte, add_zero, Finset.sum_const_zero,
      hf0 r ha0]
  · intro p hgt ha habs hm hc; rw [hc, hfpos r p hgt ha habs hm]
    exact sum_pair_both_iff
      (fun q ↦ and_congr_left' (by rw [Fin.lt_def, Fin.lt_def]; dsimp; omega))
      (fun q ↦ and_congr_left' (by rw [Fin.lt_def, Fin.lt_def]; dsimp; omega))
  · intro p hlt ha habs hm hc; rw [hc, hfneg r p hlt ha habs hm]
    refine sum_pair_split_iff p (fun q ↦ Q q r) (fun q ↦ q < p ∧ Q q r) ?_ (fun h ↦ lt_irrefl p h.1)
      fun q hqp ↦ ⟨?_, ?_⟩
    · have h1 : (⟨2 * p.1 + 1, by omega⟩ : Fin (2 * k + 1)) < ⟨2 * p.1 + 2, by omega⟩ :=
        Fin.lt_def.mpr (by change 2 * p.1 + 1 < 2 * p.1 + 2; omega)
      simp only [h1, true_and, lt_irrefl, false_and, ↓reduceIte, add_zero]
    · exact and_congr_left' (by rw [Fin.lt_def, Fin.lt_def]; dsimp; omega)
    · exact and_congr_left' (by rw [Fin.lt_def, Fin.lt_def]; dsimp; omega)

private lemma leftStat_set_eq {n k : ℕ} (ρ : StandardSignedPartition n k)
    (P : Fin (2 * k + 1) → ℤ → Prop) [∀ j s, Decidable (P j s)]
    (Q : Fin k → Fin n → Prop) [∀ q r, Decidable (Q q r)]
    (S : Fin n → Finset ℕ) (F : Fin n → ℕ)
    (hpos : ∀ j : Fin (2 * k + 1), j ≠ 0 → ∀ s : ℤ, P j s → 0 < s)
    (hodd : ∀ (q : Fin k) (r : Fin n), P ⟨2 * q.1 + 1, by omega⟩ ((r.1 : ℤ) + 1) ↔ Q q r)
    (heven : ∀ (q : Fin k) (r : Fin n), P ⟨2 * q.1 + 2, by omega⟩ ((r.1 : ℤ) + 1) ↔ Q q r)
    (hbds : ∀ (r : Fin n) (m : ℕ), m ∈ S r → 1 ≤ m ∧ m ≤ k)
    (hiff : ∀ (q : Fin k) (r : Fin n),
      ((r.1 : ℤ) + 1) ∉ ρ.blocks ⟨2 * q.1 + 1, by omega⟩ →
      ((r.1 : ℤ) + 1) ∉ ρ.blocks ⟨2 * q.1 + 2, by omega⟩ → (Q q r ↔ q.1 + 1 ∈ S r))
    (hf0 : ∀ r, (toSRGF ρ).val.pairVal r = 0 → F r = 0)
    (hfpos : ∀ r (p : Fin k), 0 < (toSRGF ρ).val.pairVal r →
      (toSRGF ρ).val.pairVal r = (p.1 : ℤ) + 1 → ((toSRGF ρ).val.pairVal r).natAbs = p.1 + 1 →
      F r = 2 * #((S r).filter (· < p.1 + 1)))
    (hfneg : ∀ r (p : Fin k), (toSRGF ρ).val.pairVal r < 0 →
      (toSRGF ρ).val.pairVal r = -((p.1 : ℤ) + 1) → ((toSRGF ρ).val.pairVal r).natAbs = p.1 + 1 →
      ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 2, by omega⟩ →
      F r = (if Q p r then 1 else 0) + 2 * #((S r).filter (· < p.1 + 1))) :
    (∑ j ∈ (Finset.univ : Finset (Fin (2 * k + 1))).filter (0 < ·.1),
        ∑ i ∈ Finset.Ioi j, #((ρ.blocks i).filter (P j))) =
      ∑ r : Fin n, F r := by
  have hflt : ∀ (r : Fin n) (p : Fin k),
      ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 1, by omega⟩ ∨
        ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 2, by omega⟩ →
      #(Finset.univ.filter fun q : Fin k ↦ q < p ∧ Q q r) = #((S r).filter (· < p.1 + 1)) := by
    intro r p hp; rw [card_filter_fin_eq _ (hbds r)]; congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Nat.add_lt_add_iff_right]
    exact and_congr_right fun hqp ↦
      let hnm := notMem_pair_of_ne ρ r (ne_of_gt (Fin.lt_def.mpr hqp)) hp
      hiff q r hnm.1 hnm.2
  exact leftStat_toSRGF_eq ρ P Q F hpos hodd heven hf0
    (fun r p hgt ha habs hm ↦ by rw [hflt r p (Or.inl hm), hfpos r p hgt ha habs])
    (fun r p hlt ha habs hm ↦ by rw [hflt r p (Or.inr hm), hfneg r p hlt ha habs hm])

/-! ### 2. `lbBVec`, `majSRGF`, and `lsBVec` -/

/-- Type B left-bigger vector $lb_B(w)$ of a signed restricted growth function $w \in SR_n$. -/
def lbBVec {n : ℕ} (w : SignedRestrictedGrowthWord n) : Fin (2 * n + 1) → ℕ :=
  mkPairVec
    (fun r ↦ if w.pairVal r = 0 then #(leftPosSet w r) else if 0 < w.pairVal r then
      1 + 2 * #((leftPosSet w r).filter ((w.pairVal r).natAbs < ·)) else 0)
    (fun r ↦ if w.pairVal r = 0 then #(leftPosSet w r) else if 0 < w.pairVal r then 0
      else 2 * #((leftPosSet w r).filter ((w.pairVal r).natAbs < ·)))
lemma lbBVec_def {n : ℕ} (w : SignedRestrictedGrowthWord n) : lbBVec w = mkPairVec
    (fun r ↦ if w.pairVal r = 0 then #(leftPosSet w r) else if 0 < w.pairVal r then
      1 + 2 * #((leftPosSet w r).filter ((w.pairVal r).natAbs < ·)) else 0)
    (fun r ↦ if w.pairVal r = 0 then #(leftPosSet w r) else if 0 < w.pairVal r then 0
      else 2 * #((leftPosSet w r).filter ((w.pairVal r).natAbs < ·))) := rfl
@[simp, grind =] lemma lbBVec_zero {n : ℕ} (w : SignedRestrictedGrowthWord n) : lbBVec w 0 = 0 :=
  rfl
@[simp, grind =] lemma lbBVec_odd {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n) :
    lbBVec w ⟨2 * r.1 + 1, by omega⟩ = if w.pairVal r = 0 then #(leftPosSet w r)
      else if 0 < w.pairVal r then 1 + 2 * #((leftPosSet w r).filter ((w.pairVal r).natAbs < ·))
      else 0 := mkPairVec_odd _ _ r
@[simp, grind =] lemma lbBVec_even {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n) :
    lbBVec w ⟨2 * r.1 + 2, by omega⟩ = if w.pairVal r = 0 then #(leftPosSet w r)
      else if 0 < w.pairVal r then 0
      else 2 * #((leftPosSet w r).filter ((w.pairVal r).natAbs < ·)) := mkPairVec_even _ _ r

/-- Type B left-bigger statistic $lb_B(w) = \sum_i lb_B(w)_i$ on $SR_n$. -/
def lbB {n : ℕ} (w : SignedRestrictedGrowthWord n) : ℕ := ∑ idx : Fin (2 * n + 1), lbBVec w idx
lemma lbB_def {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    lbB w = ∑ idx : Fin (2 * n + 1), lbBVec w idx := rfl

/-- The sum of digits of $lb_B(f(\rho))$ equals the inversion statistic $\mathrm{inv}(\rho)$. -/
theorem lbB_toSRGF {n k : ℕ} (ρ : StandardSignedPartition n k) : lbB (toSRGF ρ).val = ρ.inv := by
  rw [lbB_def, lbBVec_def, sum_mkPairVec, OrderedSignedPartition.inv_def]; symm
  refine rightStat_set_eq ρ (fun j s ↦ (ρ.minAbs j : ℤ) ≤ s)
    (fun q r ↦ ρ.minAbs ⟨2 * q.1 + 2, by omega⟩ ≤ r.1 + 1) (leftPosSet (toSRGF ρ).val) _
    (fun j hj _ hs ↦ by have := ρ.minAbs_pos_of_ne_zero hj; omega)
    (fun q _ ↦ by rw [← ρ.minAbs_pair_even q]; omega) (fun _ _ ↦ by omega) (bounds_leftPosSet ρ)
    (fun q r _ h2 ↦ minAbs_le_iff_mem_leftPosSet ρ r q h2)
    (fun r ha ↦ by simp only [ha, ↓reduceIte, two_mul]) (fun r p hgt _ habs hm ↦ ?_)
    (fun r p hlt _ habs ↦ by simp only [ne_of_lt hlt, not_lt_of_gt hlt, ↓reduceIte, habs, zero_add])
  simp only [ne_of_gt hgt, hgt, ↓reduceIte, habs, add_zero]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (minAbs_even_le_of_mem_pair ρ r p (Or.inl hm)) h]

/-- Equivalently, $lb_B(f(\rho)) = ros_B(\rho)$. -/
theorem lbB_toSRGF_eq_rosB {n k : ℕ} (ρ : StandardSignedPartition n k) :
    lbB (toSRGF ρ).val = ρ.rosB := lbB_toSRGF ρ

/-- Pair-indexed major index $\mathrm{maj}(w)$ on $SR_n$ defined via $lb_B(w)$. -/
def majSRGF {n : ℕ} (w : SignedRestrictedGrowthWord n) : ℕ :=
  ∑ r : Fin n,
    if w.pairVal r = 0 then if 0 < lbBVec w ⟨2 * r.1 + 1, by omega⟩ then 1 else 0
    else if 0 < w.pairVal r then
      if 0 < lbBVec w ⟨2 * r.1 + 1, by omega⟩ then 2 * (w.pairVal r).natAbs else 0
    else if 0 < lbBVec w ⟨2 * r.1 + 2, by omega⟩ then 2 * (w.pairVal r).natAbs + 1 else 0
lemma majSRGF_def {n : ℕ} (w : SignedRestrictedGrowthWord n) : majSRGF w = ∑ r : Fin n,
    if w.pairVal r = 0 then if 0 < lbBVec w ⟨2 * r.1 + 1, by omega⟩ then 1 else 0
    else if 0 < w.pairVal r then
      if 0 < lbBVec w ⟨2 * r.1 + 1, by omega⟩ then 2 * (w.pairVal r).natAbs else 0
    else if 0 < lbBVec w ⟨2 * r.1 + 2, by omega⟩ then 2 * (w.pairVal r).natAbs + 1 else 0 := rfl

/-- For every standard signed partition $\rho \in S_B(\langle n \rangle, k)$, the SRGF major index
satisfies $\mathrm{maj}(f(\rho)) = \mathrm{maj}(\rho)$. -/
theorem majSRGF_toSRGF {n k : ℕ} (ρ : StandardSignedPartition n k) :
    majSRGF (toSRGF ρ).val = ρ.maj := by
  rw [majSRGF_def, OrderedSignedPartition.maj_def]
  have hnat : ∀ y : Fin n, ((toSRGF ρ).val.pairVal y).natAbs =
      ((ρ.blockOf ((y.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange y)).1 + 1) / 2 := fun y ↦
    toSRGF_pairVal_cases ρ y (fun ha _ hc ↦ by rw [ha, hc]; simp)
      (fun p _ _ habs _ hc ↦ by rw [habs, hc]; dsimp; omega)
      (fun p _ _ habs _ hc ↦ by rw [habs, hc]; dsimp; omega)
  refine Finset.sum_congr rfl fun r _ ↦ toSRGF_pairVal_cases ρ r ?_ ?_ ?_
  · intro ha0 _ hc0; simp only [ha0, ↓reduceIte, lbBVec_odd, hc0, Fin.val_zero, zero_add]
    have hiff : (0 < #(leftPosSet (toSRGF ρ).val r)) ↔ ∃ y : Fin n, y < r ∧
        (0 : Fin (2 * k + 1)) < ρ.blockOf ((y.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange y) := by
      refine ⟨fun hpos ↦ ?_, fun ⟨y, hyr, hltb⟩ ↦ ?_⟩
      · obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
        obtain ⟨hmpos, y, hyr, hmy⟩ := (mem_leftPosSet_iff _ _ _).mp hm
        exact ⟨y, hyr, Fin.lt_def.mpr (by change 0 < _; have := hnat y; omega)⟩
      · have hyb := Fin.lt_def.mp hltb
        exact Finset.card_pos.mpr ⟨_, (mem_leftPosSet_iff _ _ _).mpr
          ⟨by change 0 < _ at hyb; have := hnat y; omega, y, hyr, rfl⟩⟩
    simp only [hiff]
  · intro p hgt ha habs _ hc
    simp only [ne_of_gt hgt, hgt, ↓reduceIte, lbBVec_odd, hc, habs]
    have hpos_lb : 0 < 1 + 2 * #((leftPosSet (toSRGF ρ).val r).filter (p.1 + 1 < ·)) := by omega
    obtain ⟨y, hyr, hwy⟩ := (toSRGF ρ).val.isSRGF.exists_neg_lt_of_pos (i := r) (j := p.1 + 1)
      (by omega) (by change (toSRGF ρ).val.pairVal r = _; omega)
    have hby_even : ((y.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 2, by omega⟩ :=
      (toSRGF_pairVal_eq_neg_iff ρ y p).mp
        (by change (toSRGF ρ).val.val ⟨2 * y.1 + 1, by omega⟩ = _; omega)
    have hby : ρ.blockOf ((y.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange y) =
        ⟨2 * p.1 + 2, by omega⟩ :=
      (ρ.blockOf_eq_iff _).mpr (by simpa [Nat.cast_add, Nat.cast_one] using hby_even)
    have hex : ∃ y : Fin n, y < r ∧ (⟨2 * p.1 + 1, by omega⟩ : Fin (2 * k + 1)) <
        ρ.blockOf ((y.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange y) :=
      ⟨y, hyr, by rw [hby, Fin.lt_def]; change 2 * p.1 + 1 < 2 * p.1 + 2; omega⟩
    simp only [hpos_lb, hex, ↓reduceIte]; change 2 * (p.1 + 1) = 2 * p.1 + 1 + 1; omega
  · intro p hlt _ habs _ hc
    simp only [ne_of_lt hlt, not_lt_of_gt hlt, ↓reduceIte, lbBVec_even, hc, habs]
    have hiff : (0 < 2 * #((leftPosSet (toSRGF ρ).val r).filter (p.1 + 1 < ·))) ↔
        ∃ y : Fin n, y < r ∧ (⟨2 * p.1 + 2, by omega⟩ : Fin (2 * k + 1)) <
          ρ.blockOf ((y.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange y) := by
      refine ⟨fun hpos ↦ ?_, fun ⟨y, hyr, hltb⟩ ↦ ?_⟩
      · have hpos' : 0 < #((leftPosSet (toSRGF ρ).val r).filter (p.1 + 1 < ·)) := by omega
        obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos'; obtain ⟨hmL, hmgt⟩ := Finset.mem_filter.mp hm
        obtain ⟨_, y, hyr, hmy⟩ := (mem_leftPosSet_iff _ _ _).mp hmL
        exact ⟨y, hyr, Fin.lt_def.mpr (by change 2 * p.1 + 2 < _; have := hnat y; omega)⟩
      · have hyb := Fin.lt_def.mp hltb
        have hmem : ((toSRGF ρ).val.pairVal y).natAbs ∈
            (leftPosSet (toSRGF ρ).val r).filter (p.1 + 1 < ·) :=
          Finset.mem_filter.mpr ⟨(mem_leftPosSet_iff _ _ _).mpr
            ⟨by change 2 * p.1 + 2 < _ at hyb; have := hnat y; omega, y, hyr, rfl⟩,
            by change 2 * p.1 + 2 < _ at hyb; have := hnat y; omega⟩
        have := Finset.card_pos.mpr ⟨_, hmem⟩; omega
    simp only [hiff]; split_ifs
    · change 2 * (p.1 + 1) + 1 = 2 * p.1 + 2 + 1; omega
    · rfl

/-- Literal flat-index transcription of the SRGF major index formula summing $t_i$ over
indices $i \in \{0, \dots, 2n\}$ with $lb_B(w)_i > 0$. -/
def majSRGFLiteral {n : ℕ} (w : SignedRestrictedGrowthWord n) : ℕ :=
  ∑ i : Fin (2 * n + 1), if 0 < lbBVec w i then
    if hi : i.1 + 1 < 2 * n + 1 then
      let next := w.val ⟨i.1 + 1, hi⟩
      if w.val i = 0 ∧ next = 0 then 1
      else if 0 < w.val i ∧ next = -w.val i then 2 * (w.val i).natAbs
      else if w.val i < 0 ∧ next = -w.val i then 2 * (w.val i).natAbs + 1 else 0
    else 0 else 0
lemma majSRGFLiteral_def {n : ℕ} (w : SignedRestrictedGrowthWord n) : majSRGFLiteral w =
  ∑ i : Fin (2 * n + 1), if 0 < lbBVec w i then
    if hi : i.1 + 1 < 2 * n + 1 then
      let next := w.val ⟨i.1 + 1, hi⟩
      if w.val i = 0 ∧ next = 0 then 1
      else if 0 < w.val i ∧ next = -w.val i then 2 * (w.val i).natAbs
      else if w.val i < 0 ∧ next = -w.val i then 2 * (w.val i).natAbs + 1 else 0
    else 0 else 0 := rfl

/-- Type B left-smaller vector $ls_B(w)$ of an SRGF $w \in SR_n$. -/
def lsBVec {n : ℕ} (w : SignedRestrictedGrowthWord n) : Fin (2 * n + 1) → ℕ :=
  mkPairVec (fun r ↦ if 0 < w.pairVal r then 2 * (w.pairVal r).natAbs - 2 else 0)
    (fun r ↦ if w.pairVal r < 0 then 2 * (w.pairVal r).natAbs - 1 else 0)
lemma lsBVec_def {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    lsBVec w = mkPairVec (fun r ↦ if 0 < w.pairVal r then 2 * (w.pairVal r).natAbs - 2 else 0)
      (fun r ↦ if w.pairVal r < 0 then 2 * (w.pairVal r).natAbs - 1 else 0) := rfl
@[simp, grind =] lemma lsBVec_zero {n : ℕ} (w : SignedRestrictedGrowthWord n) : lsBVec w 0 = 0 :=
  rfl
@[simp, grind =] lemma lsBVec_odd {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n) :
    lsBVec w ⟨2 * r.1 + 1, by omega⟩ =
      if 0 < w.pairVal r then 2 * (w.pairVal r).natAbs - 2 else 0 := mkPairVec_odd _ _ r
@[simp, grind =] lemma lsBVec_even {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n) :
    lsBVec w ⟨2 * r.1 + 2, by omega⟩ =
      if w.pairVal r < 0 then 2 * (w.pairVal r).natAbs - 1 else 0 := mkPairVec_even _ _ r

/-- Type B left-smaller statistic $ls_B(w) = \sum_i ls_B(w)_i$ on $SR_n$. -/
def lsB {n : ℕ} (w : SignedRestrictedGrowthWord n) : ℕ := ∑ idx : Fin (2 * n + 1), lsBVec w idx
lemma lsB_def {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    lsB w = ∑ idx : Fin (2 * n + 1), lsBVec w idx := rfl

private lemma card_filter_minAbs_le_eq {n k : ℕ} (ρ : StandardSignedPartition n k) (r : Fin n)
    (p : Fin k) (hp : ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 1, by omega⟩ ∨
      ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 2, by omega⟩) :
    #(Finset.univ.filter fun q : Fin k ↦ q < p ∧ ρ.minAbs ⟨2 * q.1 + 2, by omega⟩ ≤ r.1 + 1) =
      p.1 := by
  have hp_le := minAbs_even_le_of_mem_pair ρ r p hp
  have hflt : (Finset.univ.filter fun q : Fin k ↦
      q < p ∧ ρ.minAbs ⟨2 * q.1 + 2, by omega⟩ ≤ r.1 + 1) = Finset.Iio p := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio,
      and_iff_left_iff_imp]; exact fun hqp ↦ (ρ.minAbs_pair_lt_of_lt hqp).le.trans hp_le
  rw [hflt, Fin.card_Iio]

/-- The sum of digits of $ls_B(f(\rho))$ equals $los_B(\rho)$. -/
theorem lsB_toSRGF {n k : ℕ} (ρ : StandardSignedPartition n k) : lsB (toSRGF ρ).val = ρ.losB := by
  rw [lsB_def, lsBVec_def, sum_mkPairVec, OrderedSignedPartition.losB_def]; symm
  refine leftStat_toSRGF_eq ρ (fun j s ↦ (ρ.minAbs j : ℤ) ≤ s)
    (fun q r ↦ ρ.minAbs ⟨2 * q.1 + 2, by omega⟩ ≤ r.1 + 1) _
    (fun j hj _ hs ↦ by have := ρ.minAbs_pos_of_ne_zero hj; omega)
    (fun q _ ↦ by rw [← ρ.minAbs_pair_even q]; omega) (fun _ _ ↦ by omega)
    (fun r ha ↦ by simp only [ha, lt_irrefl, ↓reduceIte, add_zero])
    (fun r p hgt _ habs hm ↦ ?_) (fun r p hlt _ habs hm ↦ ?_)
  · simp only [hgt, not_lt_of_gt hgt, ↓reduceIte, habs, add_zero,
      card_filter_minAbs_le_eq ρ r p (Or.inl hm)]; omega
  · simp only [not_lt_of_gt hlt, hlt, ↓reduceIte, habs, zero_add,
      card_filter_minAbs_le_eq ρ r p (Or.inr hm)]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (minAbs_even_le_of_mem_pair ρ r p (Or.inr hm)) h]; omega

/-! ### 3. `rcbBVec`, `lcbBVec`, `robBVec`, and `lobBVec` -/

/-- Type B right-closer-bigger vector $rcb_B(w)$ of an SRGF $w \in SR_n$. -/
def rcbBVec {n : ℕ} (w : SignedRestrictedGrowthWord n) : Fin (2 * n + 1) → ℕ :=
  mkPairVec
    (fun r ↦ if w.pairVal r = 0 then #(rightPosSet w r) else if 0 < w.pairVal r then
      2 * #((rightPosSet w r).filter ((w.pairVal r).natAbs < ·)) + 1 else 0)
    (fun r ↦ if w.pairVal r = 0 then #(rightPosSet w r) else if 0 < w.pairVal r then 0
      else 2 * #((rightPosSet w r).filter ((w.pairVal r).natAbs < ·)))
lemma rcbBVec_def {n : ℕ} (w : SignedRestrictedGrowthWord n) : rcbBVec w = mkPairVec
    (fun r ↦ if w.pairVal r = 0 then #(rightPosSet w r) else if 0 < w.pairVal r then
      2 * #((rightPosSet w r).filter ((w.pairVal r).natAbs < ·)) + 1 else 0)
    (fun r ↦ if w.pairVal r = 0 then #(rightPosSet w r) else if 0 < w.pairVal r then 0
      else 2 * #((rightPosSet w r).filter ((w.pairVal r).natAbs < ·))) := rfl
@[simp, grind =] lemma rcbBVec_zero {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    rcbBVec w 0 = 0 := rfl
@[simp, grind =] lemma rcbBVec_odd {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n) :
    rcbBVec w ⟨2 * r.1 + 1, by omega⟩ = if w.pairVal r = 0 then #(rightPosSet w r)
      else if 0 < w.pairVal r then 2 * #((rightPosSet w r).filter ((w.pairVal r).natAbs < ·)) + 1
      else 0 := mkPairVec_odd _ _ r
@[simp, grind =] lemma rcbBVec_even {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n) :
    rcbBVec w ⟨2 * r.1 + 2, by omega⟩ = if w.pairVal r = 0 then #(rightPosSet w r)
      else if 0 < w.pairVal r then 0
      else 2 * #((rightPosSet w r).filter ((w.pairVal r).natAbs < ·)) := mkPairVec_even _ _ r

/-- Type B right-closer-bigger statistic $rcb_B(w) = \sum_i rcb_B(w)_i$ on $SR_n$. -/
def rcbB {n : ℕ} (w : SignedRestrictedGrowthWord n) : ℕ := ∑ idx : Fin (2 * n + 1), rcbBVec w idx
lemma rcbB_def {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    rcbB w = ∑ idx : Fin (2 * n + 1), rcbBVec w idx := rfl

/-- The sum of digits of $rcb_B(f(\rho))$ equals $rcb_B(\rho)$. -/
theorem rcbB_toSRGF {n k : ℕ} (ρ : StandardSignedPartition n k) : rcbB (toSRGF ρ).val = ρ.rcbB := by
  rw [rcbB_def, rcbBVec_def, sum_mkPairVec, OrderedSignedPartition.rcbB_def]; symm
  refine rightStat_set_eq ρ (fun j s ↦ 0 < s ∧ s ≤ (ρ.maxAbs j : ℤ))
    (fun q r ↦ r.1 + 1 ≤ ρ.maxAbs ⟨2 * q.1 + 2, by omega⟩) (rightPosSet (toSRGF ρ).val) _
    (fun _ _ _ hs ↦ hs.1) (fun q _ ↦ by rw [← ρ.maxAbs_pair_even q]; omega) (fun _ _ ↦ by omega)
    (bounds_rightPosSet ρ) (fun q r h1 h2 ↦ le_maxAbs_iff_mem_rightPosSet ρ r q h1 h2)
    (fun r ha ↦ by simp only [ha, ↓reduceIte, two_mul]) (fun r p hgt _ habs hm ↦ ?_)
    (fun r p hlt _ habs ↦ by simp only [ne_of_lt hlt, not_lt_of_gt hlt, ↓reduceIte, habs, zero_add])
  simp only [ne_of_gt hgt, hgt, ↓reduceIte, habs, add_zero]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_maxAbs_even_of_mem_pair ρ r p (Or.inl hm)) h,
    add_comm 1]

/-- Type B left-closer-bigger vector $lcb_B(w)$ of an SRGF $w \in SR_n$. -/
def lcbBVec {n : ℕ} (w : SignedRestrictedGrowthWord n) : Fin (2 * n + 1) → ℕ :=
  mkPairVec
    (fun r ↦
      if 0 < w.pairVal r then 2 * #((rightPosSet w r).filter (· < (w.pairVal r).natAbs)) else 0)
    (fun r ↦
      if w.pairVal r < 0 then 2 * #((rightPosSet w r).filter (· < (w.pairVal r).natAbs)) + 1 else 0)
lemma lcbBVec_def {n : ℕ} (w : SignedRestrictedGrowthWord n) : lcbBVec w = mkPairVec
    (fun r ↦
      if 0 < w.pairVal r then 2 * #((rightPosSet w r).filter (· < (w.pairVal r).natAbs)) else 0)
    (fun r ↦ if w.pairVal r < 0 then
      2 * #((rightPosSet w r).filter (· < (w.pairVal r).natAbs)) + 1 else 0) := rfl
@[simp, grind =] lemma lcbBVec_zero {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    lcbBVec w 0 = 0 := rfl
@[simp, grind =] lemma lcbBVec_odd {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n) :
    lcbBVec w ⟨2 * r.1 + 1, by omega⟩ =
      if 0 < w.pairVal r then 2 * #((rightPosSet w r).filter (· < (w.pairVal r).natAbs))
      else 0 := mkPairVec_odd _ _ r
@[simp, grind =] lemma lcbBVec_even {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n) :
    lcbBVec w ⟨2 * r.1 + 2, by omega⟩ =
      if w.pairVal r < 0 then 2 * #((rightPosSet w r).filter (· < (w.pairVal r).natAbs)) + 1
      else 0 := mkPairVec_even _ _ r

/-- Type B left-closer-bigger statistic $lcb_B(w) = \sum_i lcb_B(w)_i$ on $SR_n$. -/
def lcbB {n : ℕ} (w : SignedRestrictedGrowthWord n) : ℕ := ∑ idx : Fin (2 * n + 1), lcbBVec w idx
lemma lcbB_def {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    lcbB w = ∑ idx : Fin (2 * n + 1), lcbBVec w idx := rfl

/-- The sum of digits of $lcb_B(f(\rho))$ equals $lcb_B(\rho)$. -/
theorem lcbB_toSRGF {n k : ℕ} (ρ : StandardSignedPartition n k) : lcbB (toSRGF ρ).val = ρ.lcbB := by
  rw [lcbB_def, lcbBVec_def, sum_mkPairVec, OrderedSignedPartition.lcbB_def]; symm
  refine leftStat_set_eq ρ (fun j s ↦ 0 < s ∧ s ≤ (ρ.maxAbs j : ℤ))
    (fun q r ↦ r.1 + 1 ≤ ρ.maxAbs ⟨2 * q.1 + 2, by omega⟩) (rightPosSet (toSRGF ρ).val) _
    (fun _ _ _ hs ↦ hs.1) (fun q _ ↦ by rw [← ρ.maxAbs_pair_even q]; omega) (fun _ _ ↦ by omega)
    (bounds_rightPosSet ρ) (fun q r h1 h2 ↦ le_maxAbs_iff_mem_rightPosSet ρ r q h1 h2)
    (fun r ha ↦ by simp only [ha, lt_irrefl, ↓reduceIte, add_zero])
    (fun r p hgt _ habs ↦ by simp only [hgt, not_lt_of_gt hgt, ↓reduceIte, habs, add_zero])
    (fun r p hlt _ habs hm ↦ ?_)
  simp only [not_lt_of_gt hlt, hlt, ↓reduceIte, habs, zero_add]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_maxAbs_even_of_mem_pair ρ r p (Or.inr hm)) h,
    add_comm 1]

/-- Type B right-opener-bigger vector $rob_B(w)$ of an SRGF $w \in SR_n$. -/
def robBVec {n : ℕ} (w : SignedRestrictedGrowthWord n) : Fin (2 * n + 1) → ℕ :=
  mkPairVec
    (fun r ↦ if 0 < w.pairVal r then
      2 * #((rightPosSet w r \ leftPosSet w r).filter ((w.pairVal r).natAbs < ·)) else 0)
    (fun r ↦ if w.pairVal r = 0 then 2 * #(rightPosSet w r \ leftPosSet w r)
      else if w.pairVal r < 0 then
        2 * #((rightPosSet w r \ leftPosSet w r).filter ((w.pairVal r).natAbs < ·)) else 0)
lemma robBVec_def {n : ℕ} (w : SignedRestrictedGrowthWord n) : robBVec w = mkPairVec
    (fun r ↦ if 0 < w.pairVal r then
      2 * #((rightPosSet w r \ leftPosSet w r).filter ((w.pairVal r).natAbs < ·)) else 0)
    (fun r ↦ if w.pairVal r = 0 then 2 * #(rightPosSet w r \ leftPosSet w r)
      else if w.pairVal r < 0 then
        2 * #((rightPosSet w r \ leftPosSet w r).filter ((w.pairVal r).natAbs < ·)) else 0) := rfl
@[simp, grind =] lemma robBVec_zero {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    robBVec w 0 = 0 := rfl
@[simp, grind =] lemma robBVec_odd {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n) :
    robBVec w ⟨2 * r.1 + 1, by omega⟩ = if 0 < w.pairVal r then
      2 * #((rightPosSet w r \ leftPosSet w r).filter ((w.pairVal r).natAbs < ·)) else 0 :=
  mkPairVec_odd _ _ r
@[simp, grind =] lemma robBVec_even {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n) :
    robBVec w ⟨2 * r.1 + 2, by omega⟩ =
      if w.pairVal r = 0 then 2 * #(rightPosSet w r \ leftPosSet w r) else if w.pairVal r < 0 then
        2 * #((rightPosSet w r \ leftPosSet w r).filter ((w.pairVal r).natAbs < ·)) else 0 :=
  mkPairVec_even _ _ r

/-- Type B right-opener-bigger statistic $rob_B(w) = \sum_i rob_B(w)_i$ on $SR_n$. -/
def robB {n : ℕ} (w : SignedRestrictedGrowthWord n) : ℕ := ∑ idx : Fin (2 * n + 1), robBVec w idx
lemma robB_def {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    robB w = ∑ idx : Fin (2 * n + 1), robBVec w idx := rfl

/-- The sum of digits of $rob_B(f(\rho))$ equals $rob_B(\rho)$. -/
theorem robB_toSRGF {n k : ℕ} (ρ : StandardSignedPartition n k) : robB (toSRGF ρ).val = ρ.robB := by
  rw [robB_def, robBVec_def, sum_mkPairVec, OrderedSignedPartition.robB_def]; symm
  refine rightStat_set_eq ρ (fun j s ↦ 0 < s ∧ s ≤ (ρ.minAbs j : ℤ))
    (fun q r ↦ r.1 + 1 ≤ ρ.minAbs ⟨2 * q.1 + 2, by omega⟩)
    (fun r ↦ rightPosSet (toSRGF ρ).val r \ leftPosSet (toSRGF ρ).val r) _
    (fun _ _ _ hs ↦ hs.1) (fun q _ ↦ by rw [← ρ.minAbs_pair_even q]; omega) (fun _ _ ↦ by omega)
    (fun r m hm ↦ bounds_rightPosSet ρ r m (Finset.mem_sdiff.mp hm).1)
    (fun q r _ h2 ↦ le_minAbs_iff_mem_sdiff ρ r q h2)
    (fun r ha ↦ by simp only [ha, lt_irrefl, ↓reduceIte, zero_add])
    (fun r p hgt _ habs hm ↦ ?_)
    (fun r p hlt _ habs ↦ by
      simp only [ne_of_lt hlt, not_lt_of_gt hlt, hlt, ↓reduceIte, habs, zero_add])
  have hp_lt : ρ.minAbs ⟨2 * p.1 + 2, by omega⟩ < r.1 + 1 := by
    have hle := minAbs_even_le_of_mem_pair ρ r p (Or.inl hm)
    have hne := minAbs_ne_of_notMem_pair ρ r p (notMem_of_mem_of_ne ρ hm (by dsimp; omega)); omega
  simp only [ne_of_gt hgt, hgt, not_lt_of_gt hgt, ↓reduceIte, habs, add_zero,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hp_lt), zero_add]

/-- Type B left-opener-bigger vector $lob_B(w)$ of an SRGF $w \in SR_n$. -/
def lobBVec {n : ℕ} (w : SignedRestrictedGrowthWord n) : Fin (2 * n + 1) → ℕ :=
  mkPairVec (fun _ ↦ 0)
    (fun r ↦ if w.pairVal r < 0 ∧ (w.pairVal r).natAbs ∉ leftPosSet w r then 1 else 0)
lemma lobBVec_def {n : ℕ} (w : SignedRestrictedGrowthWord n) : lobBVec w = mkPairVec (fun _ ↦ 0)
    (fun r ↦ if w.pairVal r < 0 ∧ (w.pairVal r).natAbs ∉ leftPosSet w r then 1 else 0) := rfl
@[simp, grind =] lemma lobBVec_zero {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    lobBVec w 0 = 0 := rfl
@[simp, grind =] lemma lobBVec_odd {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n) :
    lobBVec w ⟨2 * r.1 + 1, by omega⟩ = 0 := mkPairVec_odd _ _ r
@[simp, grind =] lemma lobBVec_even {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n) :
    lobBVec w ⟨2 * r.1 + 2, by omega⟩ =
      if w.pairVal r < 0 ∧ (w.pairVal r).natAbs ∉ leftPosSet w r then 1 else 0 :=
  mkPairVec_even _ _ r

/-- Type B left-opener-bigger statistic $lob_B(w) = \sum_i lob_B(w)_i$ on $SR_n$. -/
def lobB {n : ℕ} (w : SignedRestrictedGrowthWord n) : ℕ := ∑ idx : Fin (2 * n + 1), lobBVec w idx
lemma lobB_def {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    lobB w = ∑ idx : Fin (2 * n + 1), lobBVec w idx := rfl

private lemma card_filter_le_minAbs_eq_zero {n k : ℕ} (ρ : StandardSignedPartition n k) (r : Fin n)
    (p : Fin k) (hp : ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 1, by omega⟩ ∨
      ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * p.1 + 2, by omega⟩) :
    #(Finset.univ.filter fun q : Fin k ↦ q < p ∧ r.1 + 1 ≤ ρ.minAbs ⟨2 * q.1 + 2, by omega⟩) =
      0 := by
  have hp_le := minAbs_even_le_of_mem_pair ρ r p hp
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q _ ⟨hqp, _⟩; have := ρ.minAbs_pair_lt_of_lt hqp; omega

/-- The sum of digits of $lob_B(f(\rho))$ equals $lob_B(\rho)$. -/
theorem lobB_toSRGF {n k : ℕ} (ρ : StandardSignedPartition n k) : lobB (toSRGF ρ).val = ρ.lobB := by
  rw [lobB_def, lobBVec_def, sum_mkPairVec, OrderedSignedPartition.lobB_def]; symm
  refine leftStat_toSRGF_eq ρ (fun j s ↦ 0 < s ∧ s ≤ (ρ.minAbs j : ℤ))
    (fun q r ↦ r.1 + 1 ≤ ρ.minAbs ⟨2 * q.1 + 2, by omega⟩) _ (fun _ _ _ hs ↦ hs.1)
    (fun q _ ↦ by rw [← ρ.minAbs_pair_even q]; omega) (fun _ _ ↦ by omega)
    (fun r ha ↦ by simp only [ha, lt_irrefl, false_and, ↓reduceIte, zero_add])
    (fun r p hgt _ _ hm ↦ by simp only [not_lt_of_gt hgt, false_and, ↓reduceIte, zero_add,
      card_filter_le_minAbs_eq_zero ρ r p (Or.inl hm), mul_zero])
    (fun r p hlt _ habs hm ↦ ?_)
  have hdiag : (r.1 + 1 ≤ ρ.minAbs ⟨2 * p.1 + 2, by omega⟩) ↔
      p.1 + 1 ∉ leftPosSet (toSRGF ρ).val r := by rw [mem_leftPosSet_toSRGF_iff]; omega
  simp only [hlt, true_and, habs, zero_add, card_filter_le_minAbs_eq_zero ρ r p (Or.inr hm),
    mul_zero, add_zero, hdiag]

/-! ### 4. `rcsBVec` and `lcsBVec` (Repaired Definitions and Literal-Formula Transcriptions) -/

/-- Repaired type B right-closer-smaller vector $rcs_B(w)$ of an SRGF $w \in SR_n$. -/
def rcsBVec {n : ℕ} (w : SignedRestrictedGrowthWord n) : Fin (2 * n + 1) → ℕ :=
  mkPairVec
    (fun r ↦ if w.pairVal r = 0 then #(leftPosSet w r \ rightPosSet w r)
      else if 0 < w.pairVal r then (if (w.pairVal r).natAbs ∉ rightPosSet w r then 1 else 0) +
        2 * #((leftPosSet w r \ rightPosSet w r).filter ((w.pairVal r).natAbs < ·)) else 0)
    (fun r ↦ if w.pairVal r = 0 then #(leftPosSet w r \ rightPosSet w r)
      else if w.pairVal r < 0 then
        2 * #((leftPosSet w r \ rightPosSet w r).filter ((w.pairVal r).natAbs < ·)) else 0)
lemma rcsBVec_def {n : ℕ} (w : SignedRestrictedGrowthWord n) : rcsBVec w = mkPairVec
    (fun r ↦ if w.pairVal r = 0 then #(leftPosSet w r \ rightPosSet w r)
      else if 0 < w.pairVal r then (if (w.pairVal r).natAbs ∉ rightPosSet w r then 1 else 0) +
        2 * #((leftPosSet w r \ rightPosSet w r).filter ((w.pairVal r).natAbs < ·)) else 0)
    (fun r ↦ if w.pairVal r = 0 then #(leftPosSet w r \ rightPosSet w r)
      else if w.pairVal r < 0 then
        2 * #((leftPosSet w r \ rightPosSet w r).filter ((w.pairVal r).natAbs < ·)) else 0) := rfl
@[simp, grind =] lemma rcsBVec_zero {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    rcsBVec w 0 = 0 := rfl
@[simp, grind =] lemma rcsBVec_odd {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n) :
    rcsBVec w ⟨2 * r.1 + 1, by omega⟩ = if w.pairVal r = 0 then #(leftPosSet w r \ rightPosSet w r)
      else if 0 < w.pairVal r then (if (w.pairVal r).natAbs ∉ rightPosSet w r then 1 else 0) +
        2 * #((leftPosSet w r \ rightPosSet w r).filter ((w.pairVal r).natAbs < ·)) else 0 :=
  mkPairVec_odd _ _ r
@[simp, grind =] lemma rcsBVec_even {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n) :
    rcsBVec w ⟨2 * r.1 + 2, by omega⟩ = if w.pairVal r = 0 then #(leftPosSet w r \ rightPosSet w r)
      else if w.pairVal r < 0 then
        2 * #((leftPosSet w r \ rightPosSet w r).filter ((w.pairVal r).natAbs < ·)) else 0 :=
  mkPairVec_even _ _ r

/-- Type B right-closer-smaller statistic $rcs_B(w) = \sum_i rcs_B(w)_i$ on $SR_n$. -/
def rcsB {n : ℕ} (w : SignedRestrictedGrowthWord n) : ℕ := ∑ idx : Fin (2 * n + 1), rcsBVec w idx
lemma rcsB_def {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    rcsB w = ∑ idx : Fin (2 * n + 1), rcsBVec w idx := rfl

/-- The sum of digits of $rcs_B(f(\rho))$ equals $rcs_B(\rho)$. -/
theorem rcsB_toSRGF {n k : ℕ} (ρ : StandardSignedPartition n k) : rcsB (toSRGF ρ).val = ρ.rcsB := by
  rw [rcsB_def, rcsBVec_def, sum_mkPairVec, OrderedSignedPartition.rcsB_def]; symm
  refine rightStat_set_eq ρ (fun j s ↦ (ρ.maxAbs j : ℤ) ≤ s)
    (fun q r ↦ ρ.maxAbs ⟨2 * q.1 + 2, by omega⟩ ≤ r.1 + 1)
    (fun r ↦ leftPosSet (toSRGF ρ).val r \ rightPosSet (toSRGF ρ).val r) _
    (fun j hj _ hs ↦ by have := ρ.minAbs_pos_of_ne_zero hj; have := ρ.minAbs_le_maxAbs j; omega)
    (fun q _ ↦ by rw [← ρ.maxAbs_pair_even q]; omega) (fun _ _ ↦ by omega)
    (fun r m hm ↦ bounds_leftPosSet ρ r m (Finset.mem_sdiff.mp hm).1)
    (fun q r h1 h2 ↦ maxAbs_le_iff_mem_sdiff ρ r q h1 h2)
    (fun r ha ↦ by simp only [ha, ↓reduceIte, two_mul]) (fun r p hgt _ habs _ ↦ ?_)
    (fun r p hlt _ habs ↦ by
      simp only [ne_of_lt hlt, not_lt_of_gt hlt, hlt, ↓reduceIte, habs, zero_add])
  have hdiag : (ρ.maxAbs ⟨2 * p.1 + 2, by omega⟩ ≤ r.1 + 1) ↔
      p.1 + 1 ∉ rightPosSet (toSRGF ρ).val r := by rw [mem_rightPosSet_toSRGF_iff]; omega
  simp only [ne_of_gt hgt, hgt, not_lt_of_gt hgt, ↓reduceIte, habs, add_zero, hdiag]

/-- Literal integer-valued transcription of the $rcs_B$ vector definition with $2(l - m)$. -/
def rcsBVecLiteral {n : ℕ} (w : SignedRestrictedGrowthWord n) : Fin (2 * n + 1) → ℤ :=
  mkPairVec
    (fun r ↦ if 0 < w.pairVal r then
      1 + 2 * ((#((leftPosSet w r).filter (· < (w.pairVal r).natAbs)) : ℤ) -
        (#((leftPosSet w r).filter ((w.pairVal r).natAbs < ·)) : ℤ)) else 0)
    (fun r ↦ if w.pairVal r < 0 ∧ (w.pairVal r).natAbs ∈ leftPosSet w r then
      2 * ((#((leftPosSet w r).filter (· < (w.pairVal r).natAbs)) : ℤ) -
        (#((leftPosSet w r).filter ((w.pairVal r).natAbs < ·)) : ℤ)) else 0)
lemma rcsBVecLiteral_def {n : ℕ} (w : SignedRestrictedGrowthWord n) : rcsBVecLiteral w = mkPairVec
    (fun r ↦ if 0 < w.pairVal r then
      1 + 2 * ((#((leftPosSet w r).filter (· < (w.pairVal r).natAbs)) : ℤ) -
        (#((leftPosSet w r).filter ((w.pairVal r).natAbs < ·)) : ℤ)) else 0)
    (fun r ↦ if w.pairVal r < 0 ∧ (w.pairVal r).natAbs ∈ leftPosSet w r then
      2 * ((#((leftPosSet w r).filter (· < (w.pairVal r).natAbs)) : ℤ) -
        (#((leftPosSet w r).filter ((w.pairVal r).natAbs < ·)) : ℤ)) else 0) := rfl

/-- Sum of `rcsBVecLiteral` entries. -/
def rcsBLiteral {n : ℕ} (w : SignedRestrictedGrowthWord n) : ℤ :=
  ∑ idx : Fin (2 * n + 1), rcsBVecLiteral w idx
lemma rcsBLiteral_def {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    rcsBLiteral w = ∑ idx : Fin (2 * n + 1), rcsBVecLiteral w idx := rfl

/-- Repaired type B left-closer-smaller vector $lcs_B(w)$ of an SRGF $w \in SR_n$. -/
def lcsBVec {n : ℕ} (w : SignedRestrictedGrowthWord n) : Fin (2 * n + 1) → ℕ :=
  mkPairVec
    (fun r ↦ if 0 < w.pairVal r then
      2 * #((leftPosSet w r \ rightPosSet w r).filter (· < (w.pairVal r).natAbs)) else 0)
    (fun r ↦ if w.pairVal r < 0 then (if (w.pairVal r).natAbs ∉ rightPosSet w r then 1 else 0) +
      2 * #((leftPosSet w r \ rightPosSet w r).filter (· < (w.pairVal r).natAbs)) else 0)
lemma lcsBVec_def {n : ℕ} (w : SignedRestrictedGrowthWord n) : lcsBVec w = mkPairVec
    (fun r ↦ if 0 < w.pairVal r then
      2 * #((leftPosSet w r \ rightPosSet w r).filter (· < (w.pairVal r).natAbs)) else 0)
    (fun r ↦ if w.pairVal r < 0 then (if (w.pairVal r).natAbs ∉ rightPosSet w r then 1 else 0) +
      2 * #((leftPosSet w r \ rightPosSet w r).filter (· < (w.pairVal r).natAbs)) else 0) := rfl
@[simp, grind =] lemma lcsBVec_zero {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    lcsBVec w 0 = 0 := rfl
@[simp, grind =] lemma lcsBVec_odd {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n) :
    lcsBVec w ⟨2 * r.1 + 1, by omega⟩ = if 0 < w.pairVal r then
      2 * #((leftPosSet w r \ rightPosSet w r).filter (· < (w.pairVal r).natAbs)) else 0 :=
  mkPairVec_odd _ _ r
@[simp, grind =] lemma lcsBVec_even {n : ℕ} (w : SignedRestrictedGrowthWord n) (r : Fin n) :
    lcsBVec w ⟨2 * r.1 + 2, by omega⟩ = if w.pairVal r < 0 then
      (if (w.pairVal r).natAbs ∉ rightPosSet w r then 1 else 0) +
        2 * #((leftPosSet w r \ rightPosSet w r).filter (· < (w.pairVal r).natAbs)) else 0 :=
  mkPairVec_even _ _ r

/-- Type B left-closer-smaller statistic $lcs_B(w) = \sum_i lcs_B(w)_i$ on $SR_n$. -/
def lcsB {n : ℕ} (w : SignedRestrictedGrowthWord n) : ℕ := ∑ idx : Fin (2 * n + 1), lcsBVec w idx
lemma lcsB_def {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    lcsB w = ∑ idx : Fin (2 * n + 1), lcsBVec w idx := rfl

/-- The sum of digits of $lcs_B(f(\rho))$ equals $lcs_B(\rho)$. -/
theorem lcsB_toSRGF {n k : ℕ} (ρ : StandardSignedPartition n k) : lcsB (toSRGF ρ).val = ρ.lcsB := by
  rw [lcsB_def, lcsBVec_def, sum_mkPairVec, OrderedSignedPartition.lcsB_def]; symm
  refine leftStat_set_eq ρ (fun j s ↦ (ρ.maxAbs j : ℤ) ≤ s)
    (fun q r ↦ ρ.maxAbs ⟨2 * q.1 + 2, by omega⟩ ≤ r.1 + 1)
    (fun r ↦ leftPosSet (toSRGF ρ).val r \ rightPosSet (toSRGF ρ).val r) _
    (fun j hj _ hs ↦ by have := ρ.minAbs_pos_of_ne_zero hj; have := ρ.minAbs_le_maxAbs j; omega)
    (fun q _ ↦ by rw [← ρ.maxAbs_pair_even q]; omega) (fun _ _ ↦ by omega)
    (fun r m hm ↦ bounds_leftPosSet ρ r m (Finset.mem_sdiff.mp hm).1)
    (fun q r h1 h2 ↦ maxAbs_le_iff_mem_sdiff ρ r q h1 h2)
    (fun r ha ↦ by simp only [ha, lt_irrefl, ↓reduceIte, add_zero])
    (fun r p hgt _ habs ↦ by simp only [hgt, not_lt_of_gt hgt, ↓reduceIte, habs, add_zero])
    (fun r p hlt _ habs _ ↦ ?_)
  have hdiag : (ρ.maxAbs ⟨2 * p.1 + 2, by omega⟩ ≤ r.1 + 1) ↔
      p.1 + 1 ∉ rightPosSet (toSRGF ρ).val r := by rw [mem_rightPosSet_toSRGF_iff]; omega
  simp only [not_lt_of_gt hlt, hlt, ↓reduceIte, habs, zero_add, hdiag]

/-- Literal transcription of the $lcs_B$ vector requiring a repeated occurrence of $\bar{1}1$
before awarding $1$ to a rightmost $\bar{1}1$. -/
def lcsBVecLiteral {n : ℕ} (w : SignedRestrictedGrowthWord n) : Fin (2 * n + 1) → ℕ :=
  mkPairVec
    (fun r ↦ if 1 < w.pairVal r then
      2 * #((leftPosSet w r \ rightPosSet w r).filter (· < (w.pairVal r).natAbs)) else 0)
    (fun r ↦ if w.pairVal r = -1 then
      if (∃ p : Fin n, p < r ∧ w.pairVal p = -1) ∧ 1 ∉ rightPosSet w r then 1 else 0
      else if w.pairVal r < -1 then (if (w.pairVal r).natAbs ∉ rightPosSet w r then 1 else 0) +
        2 * #((leftPosSet w r \ rightPosSet w r).filter (· < (w.pairVal r).natAbs)) else 0)
lemma lcsBVecLiteral_def {n : ℕ} (w : SignedRestrictedGrowthWord n) : lcsBVecLiteral w = mkPairVec
    (fun r ↦ if 1 < w.pairVal r then
      2 * #((leftPosSet w r \ rightPosSet w r).filter (· < (w.pairVal r).natAbs)) else 0)
    (fun r ↦ if w.pairVal r = -1 then
      if (∃ p : Fin n, p < r ∧ w.pairVal p = -1) ∧ 1 ∉ rightPosSet w r then 1 else 0
      else if w.pairVal r < -1 then (if (w.pairVal r).natAbs ∉ rightPosSet w r then 1 else 0) +
        2 * #((leftPosSet w r \ rightPosSet w r).filter (· < (w.pairVal r).natAbs)) else 0) := rfl

/-- Sum of `lcsBVecLiteral` entries. -/
def lcsBLiteral {n : ℕ} (w : SignedRestrictedGrowthWord n) : ℕ :=
  ∑ idx : Fin (2 * n + 1), lcsBVecLiteral w idx
lemma lcsBLiteral_def {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    lcsBLiteral w = ∑ idx : Fin (2 * n + 1), lcsBVecLiteral w idx := rfl

/-! ### 5. Benchmark Examples and Literal-Formula Counterexamples -/

/-- Benchmark standard signed partition
$0\bar{1}13\bar{3}/\bar{2}4/2\bar{4}/\bar{5}/5/\bar{6}\bar{8}/68/\bar{7}/7 \in
S_B(\langle 8 \rangle, 4)$. -/
def benchmarkPartition8 : StandardSignedPartition 8 4 :=
  { blocks := ![{0, -1, 1, 3, -3}, {-2, 4}, {2, -4}, {-5}, {5}, {-6, -8}, {6, 8}, {-7}, {7}]
    nonempty := by decide, pairwiseDisjoint := fun i j hij ↦ by revert i j hij; decide
    biUnion_eq := by decide, zero_mem_zeroBlock := by decide, neg_mem_zeroBlock := by decide
    pair_neg_eq := by decide, isStandard := by decide }

/-- Benchmark standard signed partition
$0\bar{1}13\bar{3}/\bar{2}4/2\bar{4}/\bar{5}/5/\bar{6}\bar{8}/68/\bar{7}9/7\bar{9} \in
S_B(\langle 9 \rangle, 4)$. -/
def benchmarkPartition9 : StandardSignedPartition 9 4 :=
  { blocks :=
      ![{0, -1, 1, 3, -3}, {-2, 4}, {2, -4}, {-5}, {5}, {-6, -8}, {6, 8}, {-7, 9}, {7, -9}]
    nonempty := by decide, pairwiseDisjoint := fun i j hij ↦ by revert i j hij; decide
    biUnion_eq := by decide, zero_mem_zeroBlock := by decide, neg_mem_zeroBlock := by decide
    pair_neg_eq := by decide, isStandard := by decide }

/-- SRGF word $000\bar{1}1001\bar{1}\bar{2}2\bar{3}3\bar{4}4\bar{3}3$ of `benchmarkPartition8`. -/
theorem benchmarkPartition8_toSRGF : (toSRGF benchmarkPartition8).val.val =
    ![0, 0, 0, -1, 1, 0, 0, 1, -1, -2, 2, -3, 3, -4, 4, -3, 3] := by ext i; fin_cases i <;> decide
/-- Verification of `lbBVec` and `lbB = 5` on `benchmarkPartition8`. -/
theorem benchmarkPartition8_lbB : lbBVec (toSRGF benchmarkPartition8).val =
    ![0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2] ∧
    lbB (toSRGF benchmarkPartition8).val = 5 :=
  ⟨funext fun i ↦ by fin_cases i <;> decide, by decide⟩
/-- Verification that `majSRGF` gives `10` on `benchmarkPartition8`. -/
theorem benchmarkPartition8_majSRGF :
    majSRGF (toSRGF benchmarkPartition8).val = 10 ∧ benchmarkPartition8.maj = 10 :=
  ⟨by decide, (majSRGF_toSRGF benchmarkPartition8).symm.trans (by decide)⟩
/-- Disproof of flat-index `majSRGFLiteral`: on `benchmarkPartition8` it evaluates to `3 ≠ 10`. -/
theorem benchmarkPartition8_majSRGFLiteral_ne :
    majSRGFLiteral (toSRGF benchmarkPartition8).val = 3 ∧
      majSRGFLiteral (toSRGF benchmarkPartition8).val ≠ benchmarkPartition8.maj := by
  rw [benchmarkPartition8_majSRGF.2]; decide
/-- Verification of `lsBVec` and `lsB = 21` on `benchmarkPartition8`. -/
theorem benchmarkPartition8_lsB : lsBVec (toSRGF benchmarkPartition8).val =
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 5, 0, 7, 0, 5] ∧
    lsB (toSRGF benchmarkPartition8).val = 21 :=
  ⟨funext fun i ↦ by fin_cases i <;> decide, by decide⟩
/-- Verification of `rcbB = 38` on `benchmarkPartition9`. -/
theorem benchmarkPartition9_rcbB : rcbBVec (toSRGF benchmarkPartition9).val =
    ![0, 4, 4, 0, 6, 4, 4, 7, 0, 0, 4, 0, 2, 0, 0, 0, 2, 1, 0] ∧
    rcbB (toSRGF benchmarkPartition9).val = 38 :=
  ⟨funext fun i ↦ by fin_cases i <;> decide, by decide⟩
/-- Discrepancy at the two `00` pairs of `benchmarkPartition9`: the printed vector merges each
`(4, 4)` contribution into `(0, 8)`. -/
theorem benchmarkPartition9_rcbB_paperVec_ne :
    rcbBVec (toSRGF benchmarkPartition9).val ≠
      ![0, 0, 8, 0, 6, 0, 8, 7, 0, 0, 4, 0, 2, 0, 0, 0, 2, 1, 0] := by
  intro h
  have h1 := congrFun h 1
  rw [benchmarkPartition9_rcbB.1] at h1
  revert h1; decide
/-- Verification of `lcbBVec` and `lcbB = 7` on `benchmarkPartition8`. -/
theorem benchmarkPartition8_lcbB : lcbBVec (toSRGF benchmarkPartition8).val =
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 3, 0, 1] ∧
    lcbB (toSRGF benchmarkPartition8).val = 7 :=
  ⟨funext fun i ↦ by fin_cases i <;> decide, by decide⟩
/-- Verification of `robBVec` and `robB = 32` on `benchmarkPartition8`. -/
theorem benchmarkPartition8_robB : robBVec (toSRGF benchmarkPartition8).val =
    ![0, 0, 8, 0, 6, 0, 6, 6, 0, 0, 4, 0, 2, 0, 0, 0, 0] ∧
    robB (toSRGF benchmarkPartition8).val = 32 :=
  ⟨funext fun i ↦ by fin_cases i <;> decide, by decide⟩
/-- Verification of `lobBVec` and `lobB = 4` on `benchmarkPartition8`. -/
theorem benchmarkPartition8_lobB : lobBVec (toSRGF benchmarkPartition8).val =
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0] ∧
    lobB (toSRGF benchmarkPartition8).val = 4 :=
  ⟨funext fun i ↦ by fin_cases i <;> decide, by decide⟩
/-- Verification of `rcsBVec` (`000000000100250`) and `rcsB = 8` on `examplePartition1`. -/
theorem examplePartition1_rcsB :
    rcsBVec (toSRGF examplePartition1).val = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 5, 0] ∧
      rcsB (toSRGF examplePartition1).val = 8 :=
  ⟨funext fun i ↦ by fin_cases i <;> decide, by decide⟩

/-- Counterexample partition $02\bar{2}/\bar{1}/1 \in S_B(\langle 2 \rangle, 1)$ refuting
`rcsBLiteral`. -/
def rcsLiteralCounterexample : StandardSignedPartition 2 1 :=
  { blocks := ![{0, 2, -2}, {-1}, {1}]
    nonempty := by decide, pairwiseDisjoint := fun i j hij ↦ by revert i j hij; decide
    biUnion_eq := by decide, zero_mem_zeroBlock := by decide, neg_mem_zeroBlock := by decide
    pair_neg_eq := by decide, isStandard := by decide }
/-- On `0 2 -2 / -1 / 1`, `rcsBLiteral` gives `0` whereas `rcsB` equals `2`. -/
theorem rcsLiteralCounterexample_ne : rcsBLiteral (toSRGF rcsLiteralCounterexample).val = 0 ∧
    rcsLiteralCounterexample.rcsB = 2 ∧
    rcsBLiteral (toSRGF rcsLiteralCounterexample).val ≠ (rcsLiteralCounterexample.rcsB : ℤ) := by
  have hr := (rcsB_toSRGF rcsLiteralCounterexample).symm.trans (by decide : _ = 2); rw [hr]; decide
/-- On `examplePartition1`, `rcsBVecLiteral` produces `-3 ≠ 5` at position `13` ($x = 7$). -/
theorem examplePartition1_rcsBVecLiteral_ne :
    rcsBVecLiteral (toSRGF examplePartition1).val ⟨13, by omega⟩ = -3 ∧
      rcsBVec (toSRGF examplePartition1).val ⟨13, by omega⟩ = 5 := by decide
/-- Verification of `lcsBVec` (`0000000000304040560`) and `lcsB = 22` on `benchmarkPartition9`. -/
theorem benchmarkPartition9_lcsB : lcsBVec (toSRGF benchmarkPartition9).val =
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 4, 0, 5, 6, 0] ∧
    lcsB (toSRGF benchmarkPartition9).val = 22 :=
  ⟨funext fun i ↦ by fin_cases i <;> decide, by decide⟩

/-- Counterexample partition $0/\bar{1}/1 \in S_B(\langle 1 \rangle, 1)$ refuting `lcsBLiteral`. -/
def lcsLiteralCounterexample : StandardSignedPartition 1 1 :=
  { blocks := ![{0}, {-1}, {1}]
    nonempty := by decide, pairwiseDisjoint := fun i j hij ↦ by revert i j hij; decide
    biUnion_eq := by decide, zero_mem_zeroBlock := by decide, neg_mem_zeroBlock := by decide
    pair_neg_eq := by decide, isStandard := by decide }
/-- On `0 / -1 / 1`, `lcsBLiteral` gives `0` whereas `lcsB` equals `1`. -/
theorem lcsLiteralCounterexample_ne : lcsBLiteral (toSRGF lcsLiteralCounterexample).val = 0 ∧
    lcsLiteralCounterexample.lcsB = 1 ∧
    lcsBLiteral (toSRGF lcsLiteralCounterexample).val ≠ lcsLiteralCounterexample.lcsB := by
  have hl := (lcsB_toSRGF lcsLiteralCounterexample).symm.trans (by decide : _ = 1); rw [hl]; decide

end Papers.arxiv_2404_14439

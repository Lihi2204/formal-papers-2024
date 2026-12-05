module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Jörg Brüdern and Simon L. Rydin Myerson, "Expander estimates for cubes",
arXiv:2409.16795v2, https://arxiv.org/abs/2409.16795v2.
Original paper copyright (c) 2024-2025 Jörg Brüdern and Simon L. Rydin Myerson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv-2409.16795/README.md.
-/

public import Papers.arxiv_2409_16795.Defs

/-!
# Unit-Interval Farey Dissection, Pruned Major Arcs, and Envelope Comparison

This module formalizes the Farey major/minor dissection of $[0, 1]$, the pruned major arcs
$\mathfrak{N}(q, a)$ with $Q = P^{3/4}$, the envelope functions $\Upsilon_w(\alpha)$ and
$\Xi(\alpha)$, the $P^{1/4}$-primorial $\varpi$, and the pointwise envelope comparisons between
$\Upsilon_w$ and $\Xi$ in Section 1 of Jörg Brüdern and Simon L. Rydin Myerson,
*"Expander estimates for cubes"* (`arXiv:2409.16795`).

## Main declarations

- `Papers.«arxiv-2409.16795».cubeMajorArc`, `Papers.«arxiv-2409.16795».cubeMajorArcs`,
  `Papers.«arxiv-2409.16795».cubeMinorArcs`, `Papers.«arxiv-2409.16795».disjoint_cubeMajorArc`:
  individual and union Farey major arcs $\mathfrak{M}(q, a)$, minor-arc complement $\mathfrak{m}$,
  and pairwise disjointness.
- `Papers.«arxiv-2409.16795».upsilonWeight`, `Papers.«arxiv-2409.16795».upsilonWeight_eq_of_mem`:
  major-arc weight function $\Upsilon_w(\alpha)$.
- `Papers.«arxiv-2409.16795».prunedMajorArc`, `Papers.«arxiv-2409.16795».prunedMajorArcs`,
  `Papers.«arxiv-2409.16795».xiWeight`, `Papers.«arxiv-2409.16795».cubePrimorial`: pruned
  major arcs $\mathfrak{N}(q, a)$, pruned weight $\Xi(\alpha)$, and primorial $\varpi$.
- `Papers.«arxiv-2409.16795».upsilonWeight_le_of_not_mem_prunedMajorArcs`,
  `Papers.«arxiv-2409.16795».upsilonWeight_primorial_le_three_mul_xiWeight_of_mem`: pointwise
  major-to-pruned envelope bounds used in deducing Theorem 1.3 (`\label{thm32}`) from Theorem 1.2
  (`\label{thm31}`).

## Source correspondence

- `expander-accepted-arxiv.tex` (lines 296–325): `cubeMajorArc`,
  `cubeMajorArcs`, `cubeMinorArcs`, `upsilonWeight`, `prunedMajorArc`, `prunedMajorArcs`,
  `xiWeight`, `cubePrimorial`, `upsilonWeight_le_of_not_mem_prunedMajorArcs`, and
  `upsilonWeight_primorial_le_three_mul_xiWeight_of_mem`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open CircleMethod Finset

/-! ### Unit-interval Farey and pruned dissections -/

/-- Individual major arc
$\mathfrak{M}(q, a) = \{\alpha \in [0, 1] : |q\alpha - a| \le (6 H P)^{-1}\}$ (line 298). -/
def cubeMajorArc (P H : ℝ) (q a : ℕ) : Set ℝ :=
  {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ |(q : ℝ) * α - (a : ℝ)| ≤ 1 / (6 * H * P)}

/-- Definitional equality for `cubeMajorArc`. -/
theorem cubeMajorArc_def (P H : ℝ) (q a : ℕ) :
    cubeMajorArc P H q a =
      {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ |(q : ℝ) * α - (a : ℝ)| ≤ 1 / (6 * H * P)} := rfl

@[simp, grind =]
theorem mem_cubeMajorArc_iff {P H : ℝ} {q a : ℕ} {α : ℝ} :
    α ∈ cubeMajorArc P H q a ↔
      α ∈ Set.Icc (0 : ℝ) 1 ∧ |(q : ℝ) * α - (a : ℝ)| ≤ 1 / (6 * H * P) := Iff.rfl

/-- Union
$\mathfrak{M} = \bigcup_{1 \le q \le P}
\bigcup_{0 \le a \le q,\, \gcd(a, q) = 1} \mathfrak{M}(q, a)$
of major arcs in $[0, 1]$ (line 301). -/
def cubeMajorArcs (P H : ℝ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 ⌊P⌋₊, ⋃ a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q),
    cubeMajorArc P H q a

/-- Definitional equality for `cubeMajorArcs`. -/
theorem cubeMajorArcs_def (P H : ℝ) :
    cubeMajorArcs P H =
      ⋃ q ∈ Finset.Icc 1 ⌊P⌋₊, ⋃ a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q),
        cubeMajorArc P H q a := rfl

/-- Minor-arc complement $\mathfrak{m} = [0, 1] \setminus \mathfrak{M}$ (line 301). -/
def cubeMinorArcs (P H : ℝ) : Set ℝ :=
  Set.Icc (0 : ℝ) 1 \ cubeMajorArcs P H

/-- Definitional equality for `cubeMinorArcs`. -/
theorem cubeMinorArcs_def (P H : ℝ) :
    cubeMinorArcs P H = Set.Icc (0 : ℝ) 1 \ cubeMajorArcs P H := rfl

/-- Pairwise disjointness of distinct reduced major arcs $\mathfrak{M}(q, a)$ when $H > 1/3$ and
$P \ge 1$ (line 301). -/
theorem disjoint_cubeMajorArc {P H : ℝ} (hP : 1 ≤ P) (hH : 1 / 3 < H)
    {q q' a a' : ℕ}
    (hq : q ∈ Finset.Icc 1 ⌊P⌋₊) (hq' : q' ∈ Finset.Icc 1 ⌊P⌋₊)
    (ha : a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q))
    (ha' : a' ∈ (Finset.Icc 0 q').filter (Nat.Coprime · q'))
    (hne : (q, a) ≠ (q', a')) :
    Disjoint (cubeMajorArc P H q a) (cubeMajorArc P H q' a') := by
  rw [Set.disjoint_left]
  intro α hα hα'
  rw [mem_cubeMajorArc_iff] at hα hα'
  simp only [Finset.mem_Icc, Finset.mem_filter] at hq hq' ha ha'
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.1
  have hq'_pos : (0 : ℝ) < q' := Nat.cast_pos.mpr hq'.1
  have hqP : (q : ℝ) ≤ P := (Nat.le_floor_iff (zero_le_one.trans hP)).mp hq.2
  have hq'P : (q' : ℝ) ≤ P := (Nat.le_floor_iff (zero_le_one.trans hP)).mp hq'.2
  have hHP : 2 * P < 6 * H * P := by nlinarith
  have hnum_ne : (a : ℤ) * q' - (a' : ℤ) * q ≠ 0 := by
    intro h0
    have heq : (a : ℤ) * q' = (a' : ℤ) * q := sub_eq_zero.mp h0
    have hqq' : q ∣ q' :=
      ha.2.symm.dvd_of_dvd_mul_left (Int.ofNat_dvd.mp ⟨a', by push_cast; linarith⟩)
    have hq'q : q' ∣ q :=
      ha'.2.symm.dvd_of_dvd_mul_left (Int.ofNat_dvd.mp ⟨a, by push_cast; linarith⟩)
    obtain rfl : q = q' := Nat.dvd_antisymm hqq' hq'q
    have haa' : a = a' := mul_right_cancel₀ (by omega : q ≠ 0) (by exact_mod_cast heq)
    exact hne (Prod.ext rfl haa')
  have h1_le : (1 : ℝ) ≤ |(a : ℝ) * q' - (a' : ℝ) * q| := by
    exact_mod_cast Int.one_le_abs hnum_ne
  have hid : (a : ℝ) * q' - (a' : ℝ) * q =
      (q : ℝ) * ((q' : ℝ) * α - a') - (q' : ℝ) * ((q : ℝ) * α - a) := by ring
  have htri : |(a : ℝ) * q' - (a' : ℝ) * q| ≤
      (q : ℝ) * |(q' : ℝ) * α - a'| + (q' : ℝ) * |(q : ℝ) * α - a| := by
    rw [hid]
    calc |(q : ℝ) * ((q' : ℝ) * α - a') - (q' : ℝ) * ((q : ℝ) * α - a)|
        ≤ |(q : ℝ) * ((q' : ℝ) * α - a')| + |(q' : ℝ) * ((q : ℝ) * α - a)| := abs_sub _ _
      _ = (q : ℝ) * |(q' : ℝ) * α - a'| + (q' : ℝ) * |(q : ℝ) * α - a| := by
          rw [abs_mul, abs_mul, abs_of_pos hq_pos, abs_of_pos hq'_pos]
  have hsum_lt : (q : ℝ) * |(q' : ℝ) * α - a'| + (q' : ℝ) * |(q : ℝ) * α - a| < 1 := by
    calc (q : ℝ) * |(q' : ℝ) * α - a'| + (q' : ℝ) * |(q : ℝ) * α - a|
        ≤ (q : ℝ) * (1 / (6 * H * P)) + (q' : ℝ) * (1 / (6 * H * P)) :=
          add_le_add (mul_le_mul_of_nonneg_left hα'.2 hq_pos.le)
            (mul_le_mul_of_nonneg_left hα.2 hq'_pos.le)
      _ = ((q : ℝ) + q') / (6 * H * P) := by ring
      _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  linarith

/-- Major-arc weight function $\Upsilon_w : \mathbb{R} \to \mathbb{R}$, equal to
$\kappa_w(q)^2 (1 + H P^2 |\alpha - a/q|)^{-1}$ on $\mathfrak{M}(q, a)$ and $0$ outside
$\mathfrak{M}$ (line 300). -/
noncomputable def upsilonWeight (P H : ℝ) (w : ℕ) (α : ℝ) : ℝ := by
  classical
  exact if h : ∃ q ∈ Finset.Icc 1 ⌊P⌋₊, ∃ a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q),
      α ∈ cubeMajorArc P H q a then
    let q := Classical.choose h
    let a := Classical.choose (Classical.choose_spec h).2
    kappaWeight w q ^ 2 * (1 + H * P ^ 2 * |α - (a : ℝ) / q|)⁻¹
  else 0

/-- Definitional equality for `upsilonWeight`. -/
theorem upsilonWeight_def (P H : ℝ) (w : ℕ) (α : ℝ) :
    upsilonWeight P H w α = by
      classical
      exact if h : ∃ q ∈ Finset.Icc 1 ⌊P⌋₊, ∃ a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q),
          α ∈ cubeMajorArc P H q a then
        let q := Classical.choose h
        let a := Classical.choose (Classical.choose_spec h).2
        kappaWeight w q ^ 2 * (1 + H * P ^ 2 * |α - (a : ℝ) / q|)⁻¹
      else 0 := rfl

theorem upsilonWeight_nonneg (P : ℝ) {H : ℝ} (hH : 0 ≤ H) (w : ℕ) (α : ℝ) :
    0 ≤ upsilonWeight P H w α := by
  rw [upsilonWeight_def]
  split_ifs with h
  · positivity
  · exact le_rfl

/-- Uniqueness of the major-arc formula for `upsilonWeight` on $\mathfrak{M}(q, a)$. -/
theorem upsilonWeight_eq_of_mem {P H : ℝ} (hP : 1 ≤ P) (hH : 1 / 3 < H)
    (w : ℕ) {q a : ℕ} (hq : q ∈ Finset.Icc 1 ⌊P⌋₊)
    (ha : a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q))
    {α : ℝ} (hα : α ∈ cubeMajorArc P H q a) :
    upsilonWeight P H w α =
      kappaWeight w q ^ 2 * (1 + H * P ^ 2 * |α - (a : ℝ) / q|)⁻¹ := by
  have hex : ∃ q' ∈ Finset.Icc 1 ⌊P⌋₊, ∃ a' ∈ (Finset.Icc 0 q').filter (Nat.Coprime · q'),
      α ∈ cubeMajorArc P H q' a' := ⟨q, hq, a, ha, hα⟩
  rw [upsilonWeight_def]
  split_ifs
  set q₀ := Classical.choose hex
  have hq₀ := Classical.choose_spec hex
  set a₀ := Classical.choose hq₀.2
  have ha₀ := Classical.choose_spec hq₀.2
  have hpairs : (q₀, a₀) = (q, a) := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_cubeMajorArc hP hH hq₀.1 hq ha₀.1 ha hne) ha₀.2 hα
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpairs
  rfl

/-- Pruned major arc $\mathfrak{N}(q, a) = \{\alpha \in [0, 1] : |q\alpha - a| \le P^{-7/4}\}$
(line 311). -/
def prunedMajorArc (P : ℝ) (q a : ℕ) : Set ℝ :=
  {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ |(q : ℝ) * α - (a : ℝ)| ≤ P ^ (-(7 / 4 : ℝ))}

/-- Definitional equality for `prunedMajorArc`. -/
theorem prunedMajorArc_def (P : ℝ) (q a : ℕ) :
    prunedMajorArc P q a =
      {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ |(q : ℝ) * α - (a : ℝ)| ≤ P ^ (-(7 / 4 : ℝ))} := rfl

@[simp, grind =]
theorem mem_prunedMajorArc_iff {P : ℝ} {q a : ℕ} {α : ℝ} :
    α ∈ prunedMajorArc P q a ↔
      α ∈ Set.Icc (0 : ℝ) 1 ∧ |(q : ℝ) * α - (a : ℝ)| ≤ P ^ (-(7 / 4 : ℝ)) := Iff.rfl

/-- Union
$\mathfrak{N} = \bigcup_{1 \le q \le P^{3/4}} \bigcup_{0 \le a \le q,\, \gcd(a, q) = 1}
\mathfrak{N}(q, a)$ of pruned major arcs (line 316). -/
def prunedMajorArcs (P : ℝ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 ⌊P ^ (3 / 4 : ℝ)⌋₊, ⋃ a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q),
    prunedMajorArc P q a

/-- Definitional equality for `prunedMajorArcs`. -/
theorem prunedMajorArcs_def (P : ℝ) :
    prunedMajorArcs P =
      ⋃ q ∈ Finset.Icc 1 ⌊P ^ (3 / 4 : ℝ)⌋₊, ⋃ a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q),
        prunedMajorArc P q a := rfl

/-- Every pruned arc $\mathfrak{N}(q, a)$ is contained in $\mathfrak{M}(q, a)$ when
$H = \sqrt{P}$ and $P \ge 6^4 = 1296$ (line 315). -/
theorem prunedMajorArc_subset_cubeMajorArc {P : ℝ} (hP : 1296 ≤ P) (q a : ℕ) :
    prunedMajorArc P q a ⊆ cubeMajorArc P (Real.sqrt P) q a := by
  intro α hα
  rw [mem_prunedMajorArc_iff] at hα
  rw [mem_cubeMajorArc_iff]
  refine ⟨hα.1, hα.2.trans ?_⟩
  have hP_pos : 0 < P := by linarith
  have h6 : (6 : ℝ) ≤ P ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 4),
      ← Real.rpow_mul hP_pos.le]
    norm_num; linarith
  have hHP : 6 * Real.sqrt P * P = 6 * P ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add_one hP_pos.ne']
    norm_num
  rw [hHP, one_div, show P ^ (-(7 / 4 : ℝ)) = (P ^ (7 / 4 : ℝ))⁻¹ from Real.rpow_neg hP_pos.le _,
    inv_le_inv₀ (by positivity) (by positivity)]
  calc 6 * P ^ (3 / 2 : ℝ)
      ≤ P ^ (1 / 4 : ℝ) * P ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = P ^ (7 / 4 : ℝ) := by rw [← Real.rpow_add hP_pos]; congr 1; norm_num

/-- Pruned major-arc weight function $\Xi : \mathbb{R} \to \mathbb{R}$, equal to
$4^{\omega(q)} (q + H P^2 |q\alpha - a|)^{-1}$ on $\mathfrak{N}(q, a)$ and $0$ outside
$\mathfrak{N}$ (line 313). -/
noncomputable def xiWeight (P H : ℝ) (α : ℝ) : ℝ := by
  classical
  exact if h : ∃ q ∈ Finset.Icc 1 ⌊P ^ (3 / 4 : ℝ)⌋₊,
      ∃ a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q), α ∈ prunedMajorArc P q a then
    let q := Classical.choose h
    let a := Classical.choose (Classical.choose_spec h).2
    (4 : ℝ) ^ q.primeFactors.card * ((q : ℝ) + H * P ^ 2 * |(q : ℝ) * α - (a : ℝ)|)⁻¹
  else 0

/-- Definitional equality for `xiWeight`. -/
theorem xiWeight_def (P H : ℝ) (α : ℝ) :
    xiWeight P H α = by
      classical
      exact if h : ∃ q ∈ Finset.Icc 1 ⌊P ^ (3 / 4 : ℝ)⌋₊,
          ∃ a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q), α ∈ prunedMajorArc P q a then
        let q := Classical.choose h
        let a := Classical.choose (Classical.choose_spec h).2
        (4 : ℝ) ^ q.primeFactors.card * ((q : ℝ) + H * P ^ 2 * |(q : ℝ) * α - (a : ℝ)|)⁻¹
      else 0 := rfl

theorem xiWeight_nonneg (P : ℝ) {H : ℝ} (hH : 0 ≤ H) (α : ℝ) :
    0 ≤ xiWeight P H α := by
  rw [xiWeight_def]
  split_ifs with h
  · positivity
  · exact le_rfl

/-- Uniqueness of the pruned-arc formula for `xiWeight` on $\mathfrak{N}(q, a)$ when
$P \ge 1296$. -/
theorem xiWeight_eq_of_mem {P : ℝ} (hP : 1296 ≤ P) {q a : ℕ}
    (hq : q ∈ Finset.Icc 1 ⌊P ^ (3 / 4 : ℝ)⌋₊)
    (ha : a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q))
    {α : ℝ} (hα : α ∈ prunedMajorArc P q a) :
    xiWeight P (Real.sqrt P) α =
      (4 : ℝ) ^ q.primeFactors.card *
        ((q : ℝ) + Real.sqrt P * P ^ 2 * |(q : ℝ) * α - (a : ℝ)|)⁻¹ := by
  have hP1 : 1 ≤ P := by linarith
  have hH : 1 / 3 < Real.sqrt P := by
    have : (1 : ℝ) < Real.sqrt P := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
    linarith
  have hqM : q ∈ Finset.Icc 1 ⌊P⌋₊ := by
    rw [Finset.mem_Icc] at hq ⊢
    refine ⟨hq.1, hq.2.trans (Nat.floor_mono ?_)⟩
    exact Real.rpow_le_self_of_one_le hP1 (by norm_num)
  have hex : ∃ q' ∈ Finset.Icc 1 ⌊P ^ (3 / 4 : ℝ)⌋₊,
      ∃ a' ∈ (Finset.Icc 0 q').filter (Nat.Coprime · q'), α ∈ prunedMajorArc P q' a' :=
    ⟨q, hq, a, ha, hα⟩
  rw [xiWeight_def]
  split_ifs
  set q₀ := Classical.choose hex
  have hq₀ := Classical.choose_spec hex
  set a₀ := Classical.choose hq₀.2
  have ha₀ := Classical.choose_spec hq₀.2
  have hq₀M : q₀ ∈ Finset.Icc 1 ⌊P⌋₊ := by
    have := Finset.mem_Icc.mp hq₀.1
    exact Finset.mem_Icc.mpr ⟨this.1, this.2.trans (Nat.floor_mono
      (Real.rpow_le_self_of_one_le hP1 (by norm_num)))⟩
  have hpairs : (q₀, a₀) = (q, a) := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_cubeMajorArc hP1 hH hq₀M hqM ha₀.1 ha hne)
      (prunedMajorArc_subset_cubeMajorArc hP q₀ a₀ ha₀.2)
      (prunedMajorArc_subset_cubeMajorArc hP q a hα)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpairs
  rfl

/-- Primorial $\varpi = \prod_{p \le P^{1/4}} p$ of primes not exceeding $P^{1/4}$ (line 318). -/
noncomputable def cubePrimorial (P : ℝ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 ⌊P ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime, p

/-- Definitional equality for `cubePrimorial`. -/
theorem cubePrimorial_def (P : ℝ) :
    cubePrimorial P = ∏ p ∈ (Finset.Icc 1 ⌊P ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime, p := rfl

theorem cubePrimorial_pos (P : ℝ) : 1 ≤ cubePrimorial P := by
  rw [cubePrimorial_def]
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp ↦
    (Finset.mem_filter.mp hp).2.ne_zero)

/-- Every prime $p \le P^{1/4}$ divides `cubePrimorial P`. -/
theorem prime_dvd_cubePrimorial {P : ℝ} {p : ℕ} (hp : p.Prime)
    (hpP : (p : ℝ) ≤ P ^ (1 / 4 : ℝ)) :
    p ∣ cubePrimorial P := by
  rw [cubePrimorial_def]
  refine Finset.dvd_prod_of_mem _ ?_
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hp.pos, Nat.le_floor hpP⟩, hp⟩

/-- Major-to-pruned envelope bound on $\mathfrak{M} \setminus \mathfrak{N}$ (line 322):
for $P \ge 1296$, $H = \sqrt{P}$, $w \ge 1$, and $\alpha \notin \mathfrak{N}$,
$\Upsilon_w(\alpha) \le 2^{36} P^{-1/2}$. -/
theorem upsilonWeight_le_of_not_mem_prunedMajorArcs {P : ℝ} (hP : 1296 ≤ P) (w : ℕ)
    {α : ℝ} (hα : α ∉ prunedMajorArcs P) :
    upsilonWeight P (Real.sqrt P) w α ≤ (2 : ℝ) ^ 36 * P ^ (-(1 / 2 : ℝ)) := by
  have hP_pos : 0 < P := by linarith
  rw [upsilonWeight_def]
  split_ifs with hex
  · set q := Classical.choose hex
    have hq := Classical.choose_spec hex
    set a := Classical.choose hq.2
    have ha := Classical.choose_spec hq.2
    have hq_mem := Finset.mem_Icc.mp hq.1
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_mem.1
    have hkap : kappaWeight w q ^ 2 ≤ (2 : ℝ) ^ 36 * (q : ℝ) ^ (-(2 / 3 : ℝ)) := by
      have hk1 := kappaWeight_le_two_pow_eighteen_mul_rpow w hq_mem.1
      have hk0 := kappaWeight_nonneg w q
      have hq_sq : ((q : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 = (q : ℝ) ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast ((q : ℝ) ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hq_pos.le]
        congr 1; norm_num
      calc kappaWeight w q ^ 2
          ≤ ((2 : ℝ) ^ 18 * (q : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := pow_le_pow_left₀ hk0 hk1 2
        _ = (2 : ℝ) ^ 36 * ((q : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := by ring
        _ = (2 : ℝ) ^ 36 * (q : ℝ) ^ (-(2 / 3 : ℝ)) := by rw [hq_sq]
    have hden_pos : 0 < 1 + Real.sqrt P * P ^ 2 * |α - (a : ℝ) / q| := by positivity
    by_cases hqQ : (q : ℝ) ≤ P ^ (3 / 4 : ℝ)
    · have hq_pruned : q ∈ Finset.Icc 1 ⌊P ^ (3 / 4 : ℝ)⌋₊ :=
        Finset.mem_Icc.mpr ⟨hq_mem.1, Nat.le_floor hqQ⟩
      have hnot_arc : ¬ |(q : ℝ) * α - (a : ℝ)| ≤ P ^ (-(7 / 4 : ℝ)) := by
        intro hle
        apply hα
        rw [prunedMajorArcs_def]
        exact Set.mem_biUnion hq_pruned (Set.mem_biUnion ha.1 ⟨ha.2.1, hle⟩)
      push Not at hnot_arc
      have hdiff_gt : P ^ (-(7 / 4 : ℝ)) / q < |α - (a : ℝ) / q| := by
        have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
        have habs : |(q : ℝ) * α - (a : ℝ)| = (q : ℝ) * |α - (a : ℝ) / q| := by
          rw [show (q : ℝ) * α - (a : ℝ) = (q : ℝ) * (α - (a : ℝ) / q) by field_simp,
            abs_mul, abs_of_pos hq_pos]
        rw [habs] at hnot_arc
        exact (div_lt_iff₀ hq_pos).mpr (by linarith)
      have hden_ge : (q : ℝ)⁻¹ * P ^ (3 / 4 : ℝ) ≤
          1 + Real.sqrt P * P ^ 2 * |α - (a : ℝ) / q| := by
        have hHP : Real.sqrt P * P ^ 2 = P ^ (5 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast P 2, ← Real.rpow_add hP_pos]
          congr 1; norm_num
        have hP_id : P ^ (5 / 2 : ℝ) * (P ^ (-(7 / 4 : ℝ)) / q) =
            (q : ℝ)⁻¹ * P ^ (3 / 4 : ℝ) := by
          calc P ^ (5 / 2 : ℝ) * (P ^ (-(7 / 4 : ℝ)) / q)
              = (q : ℝ)⁻¹ * (P ^ (5 / 2 : ℝ) * P ^ (-(7 / 4 : ℝ))) := by ring
            _ = (q : ℝ)⁻¹ * P ^ (5 / 2 + -(7 / 4 : ℝ)) := by rw [← Real.rpow_add hP_pos]
            _ = (q : ℝ)⁻¹ * P ^ (3 / 4 : ℝ) := by norm_num
        calc (q : ℝ)⁻¹ * P ^ (3 / 4 : ℝ)
            = P ^ (5 / 2 : ℝ) * (P ^ (-(7 / 4 : ℝ)) / q) := hP_id.symm
          _ ≤ Real.sqrt P * P ^ 2 * |α - (a : ℝ) / q| := by
              rw [hHP]; exact mul_le_mul_of_nonneg_left hdiff_gt.le (by positivity)
          _ ≤ 1 + Real.sqrt P * P ^ 2 * |α - (a : ℝ) / q| := le_add_of_nonneg_left zero_le_one
      have hq13 : (q : ℝ) ^ (1 / 3 : ℝ) ≤ P ^ (1 / 4 : ℝ) := by
        calc (q : ℝ) ^ (1 / 3 : ℝ)
            ≤ (P ^ (3 / 4 : ℝ)) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hq_pos.le hqQ (by positivity)
          _ = P ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul hP_pos.le]; congr 1; norm_num
      have hq_rpow : (q : ℝ) ^ (-(2 / 3 : ℝ)) * (q : ℝ) = (q : ℝ) ^ (1 / 3 : ℝ) := by
        calc (q : ℝ) ^ (-(2 / 3 : ℝ)) * (q : ℝ)
            = (q : ℝ) ^ (-(2 / 3 : ℝ)) * (q : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (q : ℝ) ^ (-(2 / 3 : ℝ) + 1) := by rw [← Real.rpow_add hq_pos]
          _ = (q : ℝ) ^ (1 / 3 : ℝ) := by norm_num
      calc kappaWeight w q ^ 2 * (1 + Real.sqrt P * P ^ 2 * |α - (a : ℝ) / q|)⁻¹
          ≤ ((2 : ℝ) ^ 36 * (q : ℝ) ^ (-(2 / 3 : ℝ))) * ((q : ℝ)⁻¹ * P ^ (3 / 4 : ℝ))⁻¹ :=
            mul_le_mul hkap (inv_anti₀ (by positivity) hden_ge) (inv_nonneg.mpr hden_pos.le)
              (by positivity)
        _ = (2 : ℝ) ^ 36 * ((q : ℝ) ^ (-(2 / 3 : ℝ)) * (q : ℝ)) * (P ^ (3 / 4 : ℝ))⁻¹ := by
            rw [mul_inv, inv_inv]; ring
        _ = (2 : ℝ) ^ 36 * (q : ℝ) ^ (1 / 3 : ℝ) * P ^ (-(3 / 4 : ℝ)) := by
            rw [hq_rpow, Real.rpow_neg hP_pos.le]
        _ ≤ (2 : ℝ) ^ 36 * P ^ (1 / 4 : ℝ) * P ^ (-(3 / 4 : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ 36 * P ^ (-(1 / 2 : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add hP_pos]; congr 2; norm_num
    · push Not at hqQ
      have hq23 : P ^ (1 / 2 : ℝ) ≤ (q : ℝ) ^ (2 / 3 : ℝ) := by
        calc P ^ (1 / 2 : ℝ)
            = (P ^ (3 / 4 : ℝ)) ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_mul hP_pos.le]; congr 1; norm_num
          _ ≤ (q : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hqQ.le (by positivity)
      have hinv1 : (1 + Real.sqrt P * P ^ 2 * |α - (a : ℝ) / q|)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
      calc kappaWeight w q ^ 2 * (1 + Real.sqrt P * P ^ 2 * |α - (a : ℝ) / q|)⁻¹
          ≤ ((2 : ℝ) ^ 36 * (q : ℝ) ^ (-(2 / 3 : ℝ))) * 1 :=
            mul_le_mul hkap hinv1 (inv_nonneg.mpr hden_pos.le) (by positivity)
        _ = (2 : ℝ) ^ 36 * ((q : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by rw [mul_one, Real.rpow_neg hq_pos.le]
        _ ≤ (2 : ℝ) ^ 36 * (P ^ (1 / 2 : ℝ))⁻¹ := by gcongr
        _ = (2 : ℝ) ^ 36 * P ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_neg hP_pos.le]
  · positivity

/-- Major-to-pruned envelope bound on $\mathfrak{N}(q, a)$ with $w = \varpi$ (lines 323–324):
for $P \ge 1296$, $H = \sqrt{P}$, and $\alpha \in \mathfrak{N}(q, a)$,
$\Upsilon_\varpi(\alpha) \le 3 \Xi(\alpha)$. -/
theorem upsilonWeight_primorial_le_three_mul_xiWeight_of_mem {P : ℝ} (hP : 1296 ≤ P)
    {q a : ℕ} (hq : q ∈ Finset.Icc 1 ⌊P ^ (3 / 4 : ℝ)⌋₊)
    (ha : a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q))
    {α : ℝ} (hα : α ∈ prunedMajorArc P q a) :
    upsilonWeight P (Real.sqrt P) (cubePrimorial P) α ≤ 3 * xiWeight P (Real.sqrt P) α := by
  have hP_pos : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hH : 1 / 3 < Real.sqrt P := by
    have : (1 : ℝ) < Real.sqrt P := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
    linarith
  have hq_mem := Finset.mem_Icc.mp hq
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_mem.1
  have hqQ : (q : ℝ) ≤ P ^ (3 / 4 : ℝ) := (Nat.le_floor_iff (by positivity)).mp hq_mem.2
  have hqM : q ∈ Finset.Icc 1 ⌊P⌋₊ :=
    Finset.mem_Icc.mpr ⟨hq_mem.1, hq_mem.2.trans (Nat.floor_mono
      (Real.rpow_le_self_of_one_le hP1 (by norm_num)))⟩
  rw [upsilonWeight_eq_of_mem hP1 hH _ hqM ha (prunedMajorArc_subset_cubeMajorArc hP q a hα),
    xiWeight_eq_of_mem hP hq ha hα]
  by_cases hcf : ∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ q
  · have hkap := kappaWeight_sq_le_of_cubeFree (cubePrimorial P) hq_mem.1 hcf
    have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
    have hden_eq : (q : ℝ) * (1 + Real.sqrt P * P ^ 2 * |α - (a : ℝ) / q|) =
        (q : ℝ) + Real.sqrt P * P ^ 2 * |(q : ℝ) * α - (a : ℝ)| := by
      have habs : |(q : ℝ) * α - (a : ℝ)| = (q : ℝ) * |α - (a : ℝ) / q| := by
        rw [show (q : ℝ) * α - (a : ℝ) = (q : ℝ) * (α - (a : ℝ) / q) by field_simp,
          abs_mul, abs_of_pos hq_pos]
      rw [habs]; ring
    calc kappaWeight (cubePrimorial P) q ^ 2 * (1 + Real.sqrt P * P ^ 2 * |α - (a : ℝ) / q|)⁻¹
        ≤ (3 * (4 : ℝ) ^ q.primeFactors.card * (q : ℝ)⁻¹) *
            (1 + Real.sqrt P * P ^ 2 * |α - (a : ℝ) / q|)⁻¹ :=
          mul_le_mul_of_nonneg_right hkap (by positivity)
      _ = 3 * ((4 : ℝ) ^ q.primeFactors.card *
            ((q : ℝ) * (1 + Real.sqrt P * P ^ 2 * |α - (a : ℝ) / q|))⁻¹) := by
          rw [mul_inv]; ring
      _ = 3 * ((4 : ℝ) ^ q.primeFactors.card *
            ((q : ℝ) + Real.sqrt P * P ^ 2 * |(q : ℝ) * α - (a : ℝ)|)⁻¹) := by rw [hden_eq]
  · push Not at hcf
    rcases hcf with ⟨p, hp, hp3⟩
    have hp3_le_q : (p : ℝ) ^ 3 ≤ q := by exact_mod_cast Nat.le_of_dvd hq_mem.1 hp3
    have hp3_le_P : (p : ℝ) ^ 3 ≤ P ^ (3 / 4 : ℝ) := hp3_le_q.trans hqQ
    have hp_le_P4 : (p : ℝ) ≤ P ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 3),
        ← Real.rpow_mul hP_pos.le, show (1 / 4 : ℝ) * 3 = 3 / 4 by norm_num]
      exact_mod_cast hp3_le_P
    rw [kappaWeight_eq_zero_of_cube_dvd hq_mem.1 hp (prime_dvd_cubePrimorial hp hp_le_P4) hp3]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity

end Papers.arxiv_2409_16795

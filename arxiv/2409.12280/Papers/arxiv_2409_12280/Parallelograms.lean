module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hagelstein, Blanca Radillo-Murguia,
   Alex Stokolos, "Remarks on the construction of $K_\sigma$ sets associated to trees not
   satisfying a separation condition", arXiv:2409.12280, https://arxiv.org/abs/2409.12280.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2409_12280.Trees

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dyadic Parallelograms, $K_\sigma$ Sets, and Directional Maximal Operators

This module formalizes under standard Lean axioms the dyadic coordinate expansion on vertices of
the binary tree $\mathscr{B}$, the convex-hull parallelograms $\rho_v$ and Kakeya-type unions
$K_\sigma$, Lebesgue strip measure identities and overlap lower bounds, the positive-measure
parallelogram crossing inequality, and the directional maximal operator $M_\Omega$ from Hagelstein,
Radillo-Murguia, and Stokolos (`arXiv:2409.12280`).

## Main declarations

* `Papers.arxiv_2409_12280.dyadicNatBits`, `Papers.arxiv_2409_12280.dyadicNat`,
  `Papers.arxiv_2409_12280.dyadicValue`, `Papers.arxiv_2409_12280.dyadicNatEquiv`:
  big-endian integer index and binary expansion $\sum_{i=1}^M 2^{-i} j_i$, concatenation and prefix
  division identities, and the bijection $\mathscr{B}_M \simeq \mathrm{Fin}(2^M)$.
* `Papers.arxiv_2409_12280.parallelogramVertices`, `Papers.arxiv_2409_12280.parallelogram`,
  `Papers.arxiv_2409_12280.mem_parallelogram_iff`, `Papers.arxiv_2409_12280.kakeyaSet`:
  the four-vertex convex-hull parallelogram $\rho_v$, its exact shear-strip characterization, and
  the union $K_\sigma = \bigcup_{h(v) = M} \rho_v$.
* `Papers.arxiv_2409_12280.volume_parallelogram_inter_strip`,
  `Papers.arxiv_2409_12280.volume_kakeyaSet_inter_open_strip_eq`,
  `Papers.arxiv_2409_12280.overlapCount`,
  `Papers.arxiv_2409_12280.volume_real_kakeyaSet_inter_strip_ge`,
  `Papers.arxiv_2409_12280.dyadicValue_sub_lt_of_volume_inter_pos`:
  Lebesgue measure $|\rho_v \cap ([1, 2] \times \mathbb{R})| = 2^{-M}$, equivalence of open and
  closed vertical strips, the overlap count $\gamma$, the area bound
  $|K_\sigma \cap ([1, 2] \times \mathbb{R})| \ge 1 - \gamma 2^{-M}$, and the slope-crossing
  inequality for pairs of positively overlapping parallelograms.
* `Papers.arxiv_2409_12280.IsRectangleWithSlope`,
  `Papers.arxiv_2409_12280.directionalMaximalOp`:
  Euclidean rectangles in $\mathbb{R}^2$ whose longest side has slope in $\Omega$ and the
  associated directional maximal operator $M_\Omega$.

## Source correspondence

* Abstract (`p51f.tex`, line 175), Section 1 (`p51f.tex`, lines 181–183), Section 2 (`p51f.tex`,
  lines 227–235), and Section 3 (`p51f.tex`, lines 257–269) in `arXiv:2409.12280`.
-/

@[expose] public section

namespace Papers.arxiv_2409_12280

/-! ### 1. Dyadic Binary Expansion and Integer Index -/

/-- Big-endian natural-number value of a binary digit list in `Fin 2`. -/
def dyadicNatBits : List (Fin 2) → ℕ
  | [] => 0
  | b :: s => b.val * 2 ^ s.length + dyadicNatBits s

@[simp] theorem dyadicNatBits_nil : dyadicNatBits [] = 0 := rfl

@[simp] theorem dyadicNatBits_cons (b : Fin 2) (s : List (Fin 2)) :
    dyadicNatBits (b :: s) = b.val * 2 ^ s.length + dyadicNatBits s := rfl

/-- Concatenating binary digit lists shifts the high-order prefix by `2 ^ t.length`. -/
theorem dyadicNatBits_append (s t : List (Fin 2)) :
    dyadicNatBits (s ++ t) = dyadicNatBits s * 2 ^ t.length + dyadicNatBits t := by
  induction s with
  | nil => simp
  | cons b s ih =>
    simp only [List.cons_append, dyadicNatBits_cons, List.length_append, ih, Nat.pow_add]; ring

/-- Every binary digit list `s` has integer value strictly less than `2 ^ s.length`. -/
theorem dyadicNatBits_lt_two_pow (s : List (Fin 2)) : dyadicNatBits s < 2 ^ s.length := by
  induction s with
  | nil => simp
  | cons b s ih =>
    have hmul : b.val * 2 ^ s.length ≤ 1 * 2 ^ s.length := Nat.mul_le_mul_right _ (by omega)
    have hpow : 2 ^ (b :: s).length = 2 ^ s.length + 2 ^ s.length := by simp [Nat.pow_succ]; omega
    simp only [dyadicNatBits_cons]; omega

/-- The integer dyadic index of a vertex `v` in `Fin (2 ^ height v)`. -/
def dyadicNat (v : BinaryVertex) : ℕ := dyadicNatBits v.bits

theorem dyadicNat_def (v : BinaryVertex) : dyadicNat v = dyadicNatBits v.bits := rfl
@[simp] theorem dyadicNat_mk (s : List (Fin 2)) : dyadicNat ⟨s⟩ = dyadicNatBits s := rfl
@[simp] theorem dyadicNat_origin : dyadicNat origin = 0 := by
  rw [dyadicNat_def, origin_bits, dyadicNatBits_nil]

/-- The integer dyadic index of `v` is strictly bounded by `2 ^ height v`. -/
theorem dyadicNat_lt_two_pow (v : BinaryVertex) : dyadicNat v < 2 ^ height v := by
  rw [dyadicNat_def, height_def]; exact dyadicNatBits_lt_two_pow v.bits

/-- Appending branch bits `s` to `u` shifts `dyadicNat u` by `2 ^ s.length` and adds
`dyadicNat ⟨s⟩`. -/
theorem dyadicNat_appendBits (u : BinaryVertex) (s : List (Fin 2)) :
    dyadicNat (appendBits u s) = dyadicNat u * 2 ^ s.length + dyadicNat ⟨s⟩ := by
  rw [dyadicNat_def, appendBits_bits, dyadicNatBits_append, ← dyadicNat_def, ← dyadicNat_mk]

@[simp] theorem dyadicNat_child (b : Fin 2) (v : BinaryVertex) :
    dyadicNat (child b v) = 2 * dyadicNat v + b.val := by
  rw [← appendBits_singleton, dyadicNat_appendBits]; simp [Nat.mul_comm]

/-- Truncating `v` to height `k ≤ height v` divides its dyadic integer index by
`2 ^ (height v - k)`. -/
theorem dyadicNat_takeHeight_eq_div {k : ℕ} {v : BinaryVertex} (hk : k ≤ height v) :
    dyadicNat (takeHeight k v) = dyadicNat v / 2 ^ (height v - k) := by
  have hsplit : (v.bits.take k) ++ (v.bits.drop k) = v.bits := List.take_append_drop k v.bits
  have htake : (v.bits.take k).length = k := List.length_take_of_le (by rwa [← height_def])
  have hsum : (v.bits.take k).length + (v.bits.drop k).length = height v := by
    rw [← List.length_append, hsplit, height_def]
  have hlen : (v.bits.drop k).length = height v - k := by omega
  have hv : dyadicNat v =
      dyadicNatBits (v.bits.take k) * 2 ^ (height v - k) + dyadicNatBits (v.bits.drop k) := by
    conv_lhs => rw [dyadicNat_def, ← hsplit]
    rw [dyadicNatBits_append, hlen]
  have hrem : dyadicNatBits (v.bits.drop k) < 2 ^ (height v - k) :=
    hlen ▸ dyadicNatBits_lt_two_pow _
  have hpos : 0 < 2 ^ (height v - k) := Nat.two_pow_pos _
  rw [dyadicNat_def, takeHeight_bits, hv, Nat.add_comm,
    Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hrem, zero_add]

/-- Inverse binary expansion constructing the `M`-bit list for `n : Fin (2 ^ M)`. -/
def dyadicBitsOfFin : (M : ℕ) → Fin (2 ^ M) → {s : List (Fin 2) // s.length = M}
  | 0, _ => ⟨[], rfl⟩
  | M + 1, n =>
    let b : Fin 2 := ⟨n.val / 2 ^ M, by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos M)]
      simpa [Nat.pow_succ, Nat.mul_comm] using n.isLt⟩
    let tail := dyadicBitsOfFin M ⟨n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩
    ⟨b :: tail.1, by simp [tail.2]⟩

private lemma dyadicNatBits_dyadicBitsOfFin (M : ℕ) (n : Fin (2 ^ M)) :
    dyadicNatBits (dyadicBitsOfFin M n).1 = n.val := by
  induction M with
  | zero => change 0 = n.val; omega
  | succ M ih =>
    let r : Fin (2 ^ M) := ⟨n.val % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩
    change (n.val / 2 ^ M) * 2 ^ (dyadicBitsOfFin M r).1.length +
      dyadicNatBits (dyadicBitsOfFin M r).1 = n.val
    rw [(dyadicBitsOfFin M r).2, ih r, Nat.mul_comm, Nat.div_add_mod]

private lemma dyadicBitsOfFin_dyadicNatBits :
    ∀ (M : ℕ) (s : List (Fin 2)) (hs : s.length = M),
      (dyadicBitsOfFin M ⟨dyadicNatBits s, hs ▸ dyadicNatBits_lt_two_pow s⟩).1 = s
  | 0, [], _ => rfl
  | M + 1, b :: s, hs => by
    have hs' : s.length = M := by simpa using hs
    have hlt : dyadicNatBits s < 2 ^ M := hs' ▸ dyadicNatBits_lt_two_pow s
    have hpos : 0 < 2 ^ M := Nat.two_pow_pos M
    have hval : dyadicNatBits (b :: s) = b.val * 2 ^ M + dyadicNatBits s := by simp [hs']
    have hdiv : dyadicNatBits (b :: s) / 2 ^ M = b.val := by
      rw [hval, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
    have hmod : dyadicNatBits (b :: s) % 2 ^ M = dyadicNatBits s := by
      rw [hval, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    let r : Fin (2 ^ M) := ⟨dyadicNatBits (b :: s) % 2 ^ M, Nat.mod_lt _ hpos⟩
    have hr_eq : r = ⟨dyadicNatBits s, hlt⟩ := Fin.ext hmod
    change (⟨dyadicNatBits (b :: s) / 2 ^ M, _⟩ : Fin 2) :: (dyadicBitsOfFin M r).1 = b :: s
    have hb_eq : (⟨dyadicNatBits (b :: s) / 2 ^ M, by
        rw [Nat.div_lt_iff_lt_mul hpos]
        simpa [Nat.pow_succ, Nat.mul_comm, hs'] using dyadicNatBits_lt_two_pow (b :: s)⟩ :
        Fin 2) = b := Fin.ext hdiv
    rw [hb_eq, hr_eq, dyadicBitsOfFin_dyadicNatBits M s hs']

/-- Equivalence between level $\mathscr{B}_M$ of the binary tree and `Fin (2 ^ M)` given by the
big-endian dyadic integer index `dyadicNat`. -/
def dyadicNatEquiv (M : ℕ) : binaryTreeLevel M ≃ Fin (2 ^ M) where
  toFun v := ⟨dyadicNat v.1,
    Nat.lt_of_lt_of_eq (dyadicNat_lt_two_pow v.1)
      (congrArg (2 ^ ·) (mem_binaryTreeLevel_iff.mp v.2))⟩
  invFun n := ⟨⟨(dyadicBitsOfFin M n).1⟩, by
    rw [mem_binaryTreeLevel_iff, height_mk]; exact (dyadicBitsOfFin M n).2⟩
  left_inv v := by
    apply Subtype.ext; apply BinaryVertex.ext
    have hv : v.1.bits.length = M := (height_def v.1).symm.trans (mem_binaryTreeLevel_iff.mp v.2)
    exact dyadicBitsOfFin_dyadicNatBits M v.1.bits hv
  right_inv n := by exact Fin.ext (dyadicNatBits_dyadicBitsOfFin M n)

@[simp] theorem dyadicNatEquiv_val (M : ℕ) (v : binaryTreeLevel M) :
    (dyadicNatEquiv M v).val = dyadicNat v.1 := rfl

/-- Two vertices on the same level $\mathscr{B}_M$ have equal dyadic integer indices if and only if
they are equal. -/
theorem dyadicNat_eq_iff_of_mem_level {M : ℕ} {u v : BinaryVertex}
    (hu : u ∈ binaryTreeLevel M) (hv : v ∈ binaryTreeLevel M) :
    dyadicNat u = dyadicNat v ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have heq : dyadicNatEquiv M ⟨u, hu⟩ = dyadicNatEquiv M ⟨v, hv⟩ := Fin.ext h
  exact congrArg Subtype.val ((dyadicNatEquiv M).injective heq)

/-- The dyadic real value $\sum_{i=1}^{h(v)} 2^{-i} j_i \in [0, 1)$ of a vertex `v` of the binary
tree $\mathscr{B}$. -/
noncomputable def dyadicValue (v : BinaryVertex) : ℝ :=
  ∑ i : Fin v.bits.length, (2 : ℝ)⁻¹ ^ (i.val + 1) * (v.bits[i.val].val : ℝ)

theorem dyadicValue_def (v : BinaryVertex) :
    dyadicValue v =
      ∑ i : Fin v.bits.length, (2 : ℝ)⁻¹ ^ (i.val + 1) * (v.bits[i.val].val : ℝ) := rfl

@[simp] theorem dyadicValue_origin : dyadicValue origin = 0 := by
  change (∑ _i : Fin 0, _) = 0; simp

private lemma dyadicValue_mk_cons (b : Fin 2) (s : List (Fin 2)) :
    dyadicValue ⟨b :: s⟩ = (2 : ℝ)⁻¹ * (b.val : ℝ) + (2 : ℝ)⁻¹ * dyadicValue ⟨s⟩ := by
  rw [dyadicValue_def, dyadicValue_def]; simp only [List.length_cons]
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, zero_add, pow_one, List.getElem_cons_zero, Fin.val_succ,
    List.getElem_cons_succ]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ']; ring

/-- The dyadic expansion `dyadicValue v` equals `dyadicNat v * 2 ^ (-height v)`. -/
theorem dyadicValue_eq_dyadicNat_div (v : BinaryVertex) :
    dyadicValue v = (dyadicNat v : ℝ) * ((2 : ℝ) ^ height v)⁻¹ := by
  obtain ⟨s⟩ := v; rw [dyadicNat_mk, height_mk]
  induction s with
  | nil => change (∑ _i : Fin 0, _) = _; simp
  | cons b s ih =>
    rw [dyadicValue_mk_cons, ih, dyadicNatBits_cons, List.length_cons]; push_cast
    have hpow : (2 : ℝ) ^ s.length ≠ 0 := by positivity
    field_simp [pow_succ]; ring

/-- Two vertices on level $\mathscr{B}_M$ have equal `dyadicValue` if and only if they are equal. -/
theorem dyadicValue_eq_iff_of_mem_level {M : ℕ} {u v : BinaryVertex}
    (hu : u ∈ binaryTreeLevel M) (hv : v ∈ binaryTreeLevel M) :
    dyadicValue u = dyadicValue v ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hhu : height u = M := mem_binaryTreeLevel_iff.mp hu
  have hhv : height v = M := mem_binaryTreeLevel_iff.mp hv
  rw [dyadicValue_eq_dyadicNat_div, dyadicValue_eq_dyadicNat_div, hhu, hhv] at h
  have hinv_ne : ((2 : ℝ) ^ M)⁻¹ ≠ 0 := by positivity
  have hnat_real : (dyadicNat u : ℝ) = (dyadicNat v : ℝ) := mul_right_cancel₀ hinv_ne h
  exact (dyadicNat_eq_iff_of_mem_level hu hv).mp (Nat.cast_injective hnat_real)

/-- Every binary vertex has nonnegative dyadic value. -/
theorem dyadicValue_nonneg (v : BinaryVertex) : 0 ≤ dyadicValue v := by
  rw [dyadicValue_eq_dyadicNat_div]; positivity

/-- The dyadic interval `[dyadicValue v, dyadicValue v + 2 ^ (-height v)]` is contained in
`[0, 1]`. -/
theorem dyadicValue_add_inv_two_pow_le_one (v : BinaryVertex) :
    dyadicValue v + ((2 : ℝ) ^ height v)⁻¹ ≤ 1 := by
  rw [dyadicValue_eq_dyadicNat_div]
  have hle_real : (dyadicNat v : ℝ) + 1 ≤ (2 : ℝ) ^ height v := by
    exact_mod_cast Nat.succ_le_of_lt (dyadicNat_lt_two_pow v)
  calc
    (dyadicNat v : ℝ) * ((2 : ℝ) ^ height v)⁻¹ + ((2 : ℝ) ^ height v)⁻¹ =
        ((dyadicNat v : ℝ) + 1) * ((2 : ℝ) ^ height v)⁻¹ := by ring
    _ ≤ (2 : ℝ) ^ height v * ((2 : ℝ) ^ height v)⁻¹ :=
        mul_le_mul_of_nonneg_right hle_real (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

/-- Every binary vertex has dyadic value strictly less than `1`. -/
theorem dyadicValue_lt_one (v : BinaryVertex) : dyadicValue v < 1 := by
  have hle := dyadicValue_add_inv_two_pow_le_one v
  have hpos : 0 < ((2 : ℝ) ^ height v)⁻¹ := by positivity
  linarith

/-- Appending branch bits `s` to `u` adds `2 ^ (-height u) * dyadicValue ⟨s⟩` to `dyadicValue u`. -/
theorem dyadicValue_appendBits (u : BinaryVertex) (s : List (Fin 2)) :
    dyadicValue (appendBits u s) = dyadicValue u + ((2 : ℝ) ^ height u)⁻¹ * dyadicValue ⟨s⟩ := by
  rw [dyadicValue_eq_dyadicNat_div, dyadicValue_eq_dyadicNat_div, dyadicValue_eq_dyadicNat_div,
    dyadicNat_appendBits, height_appendBits, height_mk, pow_add, mul_inv]; push_cast
  have hs : (2 : ℝ) ^ s.length ≠ 0 := by positivity
  calc
    ((dyadicNat u : ℝ) * (2 : ℝ) ^ s.length + (dyadicNat ⟨s⟩ : ℝ)) *
        (((2 : ℝ) ^ height u)⁻¹ * ((2 : ℝ) ^ s.length)⁻¹) =
      (dyadicNat u : ℝ) * ((2 : ℝ) ^ height u)⁻¹ *
        ((2 : ℝ) ^ s.length * ((2 : ℝ) ^ s.length)⁻¹) +
        ((2 : ℝ) ^ height u)⁻¹ * ((dyadicNat ⟨s⟩ : ℝ) * ((2 : ℝ) ^ s.length)⁻¹) := by ring
    _ = (dyadicNat u : ℝ) * ((2 : ℝ) ^ height u)⁻¹ +
        ((2 : ℝ) ^ height u)⁻¹ * ((dyadicNat ⟨s⟩ : ℝ) * ((2 : ℝ) ^ s.length)⁻¹) := by
      rw [mul_inv_cancel₀ hs, mul_one]

theorem dyadicValue_child (b : Fin 2) (v : BinaryVertex) :
    dyadicValue (child b v) = dyadicValue v + ((2 : ℝ) ^ (height v + 1))⁻¹ * (b.val : ℝ) := by
  have hsingle : dyadicValue ⟨[b]⟩ = (2 : ℝ)⁻¹ * (b.val : ℝ) := by
    rw [dyadicValue_mk_cons]
    change (2 : ℝ)⁻¹ * (b.val : ℝ) + (2 : ℝ)⁻¹ * dyadicValue origin = _
    rw [dyadicValue_origin, mul_zero, add_zero]
  rw [← appendBits_singleton, dyadicValue_appendBits, hsingle, pow_succ, mul_inv]; ring

/-- If `u.bits` is a prefix of `v.bits`, then `dyadicValue u ≤ dyadicValue v`. -/
theorem dyadicValue_le_of_isPrefix {u v : BinaryVertex} (h : u.bits <+: v.bits) :
    dyadicValue u ≤ dyadicValue v := by
  obtain ⟨s, hs⟩ := h
  rw [BinaryVertex.ext hs.symm, ← appendBits_def, dyadicValue_appendBits]
  have hnonneg : 0 ≤ ((2 : ℝ) ^ height u)⁻¹ * dyadicValue ⟨s⟩ :=
    mul_nonneg (by positivity) (dyadicValue_nonneg ⟨s⟩)
  linarith

/-- If `u.bits` is a prefix of `v.bits`, then `dyadicValue v < dyadicValue u + 2 ^ (-height u)`. -/
theorem dyadicValue_lt_add_inv_two_pow_of_isPrefix {u v : BinaryVertex} (h : u.bits <+: v.bits) :
    dyadicValue v < dyadicValue u + ((2 : ℝ) ^ height u)⁻¹ := by
  obtain ⟨s, hs⟩ := h
  rw [BinaryVertex.ext hs.symm, ← appendBits_def, dyadicValue_appendBits]
  have hlt := mul_lt_mul_of_pos_left (dyadicValue_lt_one ⟨s⟩)
    (by positivity : (0 : ℝ) < ((2 : ℝ) ^ height u)⁻¹)
  linarith

/-- Two vertices sharing a common prefix `w` have dyadic values within `2 ^ (-height w)`. -/
theorem abs_dyadicValue_sub_lt_of_common_prefix {u v w : BinaryVertex}
    (hwu : w.bits <+: u.bits) (hwv : w.bits <+: v.bits) :
    |dyadicValue u - dyadicValue v| < ((2 : ℝ) ^ height w)⁻¹ := by
  have hu_lo := dyadicValue_le_of_isPrefix hwu
  have hu_hi := dyadicValue_lt_add_inv_two_pow_of_isPrefix hwu
  have hv_lo := dyadicValue_le_of_isPrefix hwv
  have hv_hi := dyadicValue_lt_add_inv_two_pow_of_isPrefix hwv
  rw [abs_lt]; constructor <;> linarith

/-! ### 2. Parallelograms $\rho_v$ and Kakeya-Type Sets $K_\sigma$ -/

/-- The four corner vertices of the parallelogram $\rho_v \subset \mathbb{R}^2$ associated to a
level `M`, a map `σ`, and a vertex `v`. -/
noncomputable def parallelogramVertices (M : ℕ) (σ : BinaryVertex → BinaryVertex)
    (v : BinaryVertex) : Set (ℝ × ℝ) :=
  { (0, dyadicValue v),
    (0, ((2 : ℝ) ^ M)⁻¹ + dyadicValue v),
    (2, dyadicValue v + 2 * dyadicValue (σ v)),
    (2, ((2 : ℝ) ^ M)⁻¹ + dyadicValue v + 2 * dyadicValue (σ v)) }

theorem parallelogramVertices_def (M : ℕ) (σ : BinaryVertex → BinaryVertex) (v : BinaryVertex) :
    parallelogramVertices M σ v =
      { (0, dyadicValue v),
        (0, ((2 : ℝ) ^ M)⁻¹ + dyadicValue v),
        (2, dyadicValue v + 2 * dyadicValue (σ v)),
        (2, ((2 : ℝ) ^ M)⁻¹ + dyadicValue v + 2 * dyadicValue (σ v)) } := rfl

/-- The parallelogram $\rho_v \subset \mathbb{R}^2$ defined as the convex hull of its four corner
vertices. -/
noncomputable def parallelogram (M : ℕ) (σ : BinaryVertex → BinaryVertex) (v : BinaryVertex) :
    Set (ℝ × ℝ) := convexHull ℝ (parallelogramVertices M σ v)

theorem parallelogram_def (M : ℕ) (σ : BinaryVertex → BinaryVertex) (v : BinaryVertex) :
    parallelogram M σ v = convexHull ℝ (parallelogramVertices M σ v) := rfl
theorem parallelogram_congr {M : ℕ} {σ₁ σ₂ : BinaryVertex → BinaryVertex} {v : BinaryVertex}
    (h : σ₁ v = σ₂ v) : parallelogram M σ₁ v = parallelogram M σ₂ v := by
  simp only [parallelogram_def, parallelogramVertices_def, h]

/-- Exact linear-inequality characterization of membership in the parallelogram $\rho_v$. -/
theorem mem_parallelogram_iff {M : ℕ} {σ : BinaryVertex → BinaryVertex}
    {v : BinaryVertex} {p : ℝ × ℝ} :
    p ∈ parallelogram M σ v ↔
      0 ≤ p.1 ∧ p.1 ≤ 2 ∧
      dyadicValue v + dyadicValue (σ v) * p.1 ≤ p.2 ∧
      p.2 ≤ dyadicValue v + ((2 : ℝ) ^ M)⁻¹ + dyadicValue (σ v) * p.1 := by
  let a := dyadicValue v; let h := ((2 : ℝ) ^ M)⁻¹; let m := dyadicValue (σ v)
  have hh_pos : 0 < h := by positivity
  let S : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ q.1 ≤ 2 ∧ a + m * q.1 ≤ q.2 ∧ q.2 ≤ a + h + m * q.1}
  change p ∈ convexHull ℝ (parallelogramVertices M σ v) ↔ p ∈ S; constructor
  · have hsub : parallelogramVertices M σ v ⊆ S := by
      rintro q (rfl | rfl | rfl | rfl) <;>
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hconv : Convex ℝ S := by
      intro x ⟨hx0, hx2, hxlo, hxhi⟩ y ⟨hy0, hy2, hylo, hyhi⟩ α β hα hβ hαβ
      simp only [S, Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
        Prod.snd_add, Prod.smul_snd]
      refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
      · have h1 : 0 ≤ α * (x.2 - (a + m * x.1)) := mul_nonneg hα (by linarith)
        have h2 : 0 ≤ β * (y.2 - (a + m * y.1)) := mul_nonneg hβ (by linarith)
        have hid : α * x.2 + β * y.2 - (a + m * (α * x.1 + β * y.1)) =
            α * (x.2 - (a + m * x.1)) + β * (y.2 - (a + m * y.1)) + (α + β - 1) * a := by ring
        rw [hαβ] at hid; linarith
      · have h1 : 0 ≤ α * (a + h + m * x.1 - x.2) := mul_nonneg hα (by linarith)
        have h2 : 0 ≤ β * (a + h + m * y.1 - y.2) := mul_nonneg hβ (by linarith)
        have hid : a + h + m * (α * x.1 + β * y.1) - (α * x.2 + β * y.2) =
            α * (a + h + m * x.1 - x.2) + β * (a + h + m * y.1 - y.2) +
              (1 - (α + β)) * (a + h) := by ring
        rw [hαβ] at hid; linarith
    exact fun hp ↦ convexHull_min hsub hconv hp
  · rintro ⟨hx0, hx2, hylo, hyhi⟩
    let C := convexHull ℝ (parallelogramVertices M σ v)
    have hC : Convex ℝ C := convex_convexHull ℝ _
    have hv00 : ((0 : ℝ), a) ∈ C := subset_convexHull ℝ _ (by simp [parallelogramVertices_def, a])
    have hv01 : ((0 : ℝ), h + a) ∈ C :=
      subset_convexHull ℝ _ (by simp [parallelogramVertices_def, a, h])
    have hv10 : ((2 : ℝ), a + 2 * m) ∈ C :=
      subset_convexHull ℝ _ (by simp [parallelogramVertices_def, a, m])
    have hv11 : ((2 : ℝ), h + a + 2 * m) ∈ C :=
      subset_convexHull ℝ _ (by simp [parallelogramVertices_def, a, h, m])
    let t := p.1 / 2
    have ht0 : 0 ≤ t := by positivity
    have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
    have htsum : (1 - t) + t = 1 := by ring
    have hq0_mem := hC hv00 hv10 ht1 ht0 htsum
    have hq0_eq : (1 - t) • ((0 : ℝ), a) + t • ((2 : ℝ), a + 2 * m) = (p.1, a + m * p.1) := by
      ext <;> dsimp [t] <;> ring
    rw [hq0_eq] at hq0_mem
    have hq1_mem := hC hv01 hv11 ht1 ht0 htsum
    have hq1_eq :
        (1 - t) • ((0 : ℝ), h + a) + t • ((2 : ℝ), h + a + 2 * m) = (p.1, a + h + m * p.1) := by
      ext <;> dsimp [t] <;> ring
    rw [hq1_eq] at hq1_mem
    let s := (p.2 - (a + m * p.1)) / h
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hh_pos.le
    have hs1 : 0 ≤ 1 - s := by have hle : s ≤ 1 := (div_le_one hh_pos).mpr (by linarith); linarith
    have hp_mem := hC hq0_mem hq1_mem hs1 hs0 (by ring)
    have hp_eq : (1 - s) • (p.1, a + m * p.1) + s • (p.1, a + h + m * p.1) = p := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; dsimp [s]
        field_simp [hh_pos.ne']; ring
    rwa [hp_eq] at hp_mem

/-- The Kakeya-type set $K_\sigma = \bigcup_{v \in \mathscr{B}_M} \rho_v \subset \mathbb{R}^2$. -/
noncomputable def kakeyaSet (M : ℕ) (σ : BinaryVertex → BinaryVertex) : Set (ℝ × ℝ) :=
  ⋃ v ∈ binaryTreeLevel M, parallelogram M σ v

theorem kakeyaSet_def (M : ℕ) (σ : BinaryVertex → BinaryVertex) :
    kakeyaSet M σ = ⋃ v ∈ binaryTreeLevel M, parallelogram M σ v := rfl

@[simp] theorem mem_kakeyaSet_iff {M : ℕ} {σ : BinaryVertex → BinaryVertex} {p : ℝ × ℝ} :
    p ∈ kakeyaSet M σ ↔ ∃ v ∈ binaryTreeLevel M, p ∈ parallelogram M σ v := by
  simp [kakeyaSet_def]

/-- `kakeyaSet M σ` depends only on the values of `σ` on `binaryTreeLevel M`. -/
theorem kakeyaSet_congr_level {M : ℕ} {σ₁ σ₂ : BinaryVertex → BinaryVertex}
    (h : ∀ v ∈ binaryTreeLevel M, σ₁ v = σ₂ v) :
    kakeyaSet M σ₁ = kakeyaSet M σ₂ :=
  Set.iUnion₂_congr fun v hv ↦ parallelogram_congr (h v hv)

/-- `kakeyaSet M σ` depends only on the values of `σ` on `binaryTreeTrunc M`. -/
theorem kakeyaSet_congr_trunc {M : ℕ} {σ₁ σ₂ : BinaryVertex → BinaryVertex}
    (h : ∀ v ∈ binaryTreeTrunc M, σ₁ v = σ₂ v) :
    kakeyaSet M σ₁ = kakeyaSet M σ₂ :=
  kakeyaSet_congr_level fun v hv ↦
    h v (mem_binaryTreeTrunc_iff.mpr (mem_binaryTreeLevel_iff.mp hv).le)

/-! ### 3. Lebesgue Strip Measures, Overlap Count $\gamma$, and Crossing Criterion -/

/-- Every parallelogram $\rho_v$ is a closed subset of $\mathbb{R}^2$. -/
theorem isClosed_parallelogram (M : ℕ) (σ : BinaryVertex → BinaryVertex) (v : BinaryVertex) :
    IsClosed (parallelogram M σ v) := by
  have heq : parallelogram M σ v =
      {p : ℝ × ℝ | 0 ≤ p.1} ∩ ({p : ℝ × ℝ | p.1 ≤ 2} ∩
        ({p : ℝ × ℝ | dyadicValue v + dyadicValue (σ v) * p.1 ≤ p.2} ∩
         {p : ℝ × ℝ | p.2 ≤ dyadicValue v + ((2 : ℝ) ^ M)⁻¹ + dyadicValue (σ v) * p.1})) := by
    ext p; simp only [mem_parallelogram_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [heq]
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le (continuous_const.add (continuous_const.mul continuous_fst))
        continuous_snd).inter (isClosed_le continuous_snd
          (continuous_const.add (continuous_const.mul continuous_fst)))))

/-- Every parallelogram $\rho_v$ is Lebesgue measurable. -/
theorem measurableSet_parallelogram (M : ℕ) (σ : BinaryVertex → BinaryVertex) (v : BinaryVertex) :
    MeasurableSet (parallelogram M σ v) := (isClosed_parallelogram M σ v).measurableSet

/-- Every Kakeya-type set $K_\sigma$ is a closed subset of $\mathbb{R}^2$. -/
theorem isClosed_kakeyaSet (M : ℕ) (σ : BinaryVertex → BinaryVertex) :
    IsClosed (kakeyaSet M σ) :=
  (Set.toFinite (binaryTreeLevel M)).isClosed_biUnion fun v _ ↦ isClosed_parallelogram M σ v

/-- Every Kakeya-type set $K_\sigma$ is Lebesgue measurable. -/
theorem measurableSet_kakeyaSet (M : ℕ) (σ : BinaryVertex → BinaryVertex) :
    MeasurableSet (kakeyaSet M σ) := (isClosed_kakeyaSet M σ).measurableSet

private lemma volume_parallelogram_inter_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
    (M : ℕ) (σ : BinaryVertex → BinaryVertex) (v : BinaryVertex) :
    MeasureTheory.volume (parallelogram M σ v ∩ (Set.Icc a b ×ˢ Set.univ)) =
      ENNReal.ofReal ((b - a) * ((2 : ℝ) ^ M)⁻¹) := by
  let E := parallelogram M σ v ∩ (Set.Icc a b ×ˢ Set.univ)
  have hE : MeasurableSet E :=
    (measurableSet_parallelogram M σ v).inter (measurableSet_Icc.prod MeasurableSet.univ)
  change MeasureTheory.volume.prod MeasureTheory.volume E = _
  rw [MeasureTheory.Measure.prod_apply hE]
  have hsec : (fun x : ℝ ↦ MeasureTheory.volume (Prod.mk x ⁻¹' E)) =
      (Set.Icc a b).indicator (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ M)⁻¹)) := by
    ext x; by_cases hx : x ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hx]
      have hpre : Prod.mk x ⁻¹' E =
          Set.Icc (dyadicValue v + dyadicValue (σ v) * x)
            (dyadicValue v + ((2 : ℝ) ^ M)⁻¹ + dyadicValue (σ v) * x) := by
        ext y; simp only [E, Set.mem_preimage, Set.mem_inter_iff, mem_parallelogram_iff,
          Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true]
        exact ⟨fun ⟨⟨_, _, h1, h2⟩, _⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨ha.trans hx.1, hx.2.trans hb, h1, h2⟩, hx⟩⟩
      rw [hpre, Real.volume_Icc]; congr 1; ring
    · rw [Set.indicator_of_notMem hx]
      have hpre : Prod.mk x ⁻¹' E = ∅ := by
        ext y; simp only [E, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
          and_true, Set.mem_empty_iff_false, iff_false]
        exact fun ⟨_, hx_mem⟩ ↦ hx hx_mem
      simp [hpre]
  rw [hsec, MeasureTheory.lintegral_indicator measurableSet_Icc,
    MeasureTheory.setLIntegral_const, Real.volume_Icc, mul_comm,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

/-- Full planar Lebesgue measure of a single parallelogram $\rho_v$. -/
theorem volume_parallelogram (M : ℕ) (σ : BinaryVertex → BinaryVertex) (v : BinaryVertex) :
    MeasureTheory.volume (parallelogram M σ v) = ENNReal.ofReal (2 * ((2 : ℝ) ^ M)⁻¹) := by
  have heq : parallelogram M σ v = parallelogram M σ v ∩ (Set.Icc (0 : ℝ) 2 ×ˢ Set.univ) := by
    ext ⟨x, y⟩; simp only [Set.mem_inter_iff, mem_parallelogram_iff, Set.mem_prod, Set.mem_Icc,
      Set.mem_univ, and_true]
    exact ⟨fun h ↦ ⟨h, h.1, h.2.1⟩, fun ⟨h, _⟩ ↦ h⟩
  rw [heq, volume_parallelogram_inter_Icc le_rfl zero_le_two le_rfl, sub_zero]

/-- Planar Lebesgue measure of $\rho_v \cap ([1, 2] \times \mathbb{R})$ equals $2^{-M}$. -/
theorem volume_parallelogram_inter_strip (M : ℕ) (σ : BinaryVertex → BinaryVertex)
    (v : BinaryVertex) :
    MeasureTheory.volume (parallelogram M σ v ∩ (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ)) =
      ENNReal.ofReal (((2 : ℝ) ^ M)⁻¹) := by
  rw [volume_parallelogram_inter_Icc zero_le_one (by norm_num) le_rfl]; norm_num

/-- Real-valued planar Lebesgue measure of $\rho_v \cap ([1, 2] \times \mathbb{R})$ equals
$2^{-M}$. -/
theorem volume_real_parallelogram_inter_strip (M : ℕ) (σ : BinaryVertex → BinaryVertex)
    (v : BinaryVertex) :
    MeasureTheory.volume.real (parallelogram M σ v ∩ (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ)) =
      ((2 : ℝ) ^ M)⁻¹ := by
  rw [MeasureTheory.measureReal_def, volume_parallelogram_inter_strip,
    ENNReal.toReal_ofReal (by positivity)]

/-- Planar Lebesgue measure of $K_\sigma \cap ([1, 2] \times \mathbb{R})$ is at most `1`. -/
theorem volume_kakeyaSet_inter_strip_le_one (M : ℕ) (σ : BinaryVertex → BinaryVertex) :
    MeasureTheory.volume (kakeyaSet M σ ∩ (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ)) ≤ 1 := by
  let hfin := Set.toFinite (binaryTreeLevel M)
  let L := hfin.toFinset
  have hcard : L.card = 2 ^ M := by
    rw [← Set.ncard_eq_toFinset_card (binaryTreeLevel M) hfin, ncard_binaryTreeLevel]
  have hunion : kakeyaSet M σ ∩ (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ) =
      ⋃ v ∈ L, (parallelogram M σ v ∩ (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ)) := by
    ext p; simp only [L, Set.mem_inter_iff, mem_kakeyaSet_iff, Set.mem_iUnion,
      Set.Finite.mem_toFinset]
    exact ⟨fun ⟨⟨v, hv, hp⟩, hs⟩ ↦ ⟨v, hv, hp, hs⟩, fun ⟨v, hv, hp, hs⟩ ↦ ⟨⟨v, hv, hp⟩, hs⟩⟩
  rw [hunion]
  calc
    MeasureTheory.volume (⋃ v ∈ L, (parallelogram M σ v ∩ (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ))) ≤
        ∑ v ∈ L, MeasureTheory.volume (parallelogram M σ v ∩ (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ)) :=
      MeasureTheory.measure_biUnion_finset_le L _
    _ = ∑ _v ∈ L, ENNReal.ofReal (((2 : ℝ) ^ M)⁻¹) :=
      Finset.sum_congr rfl fun v _ ↦ volume_parallelogram_inter_strip M σ v
    _ = (L.card : ENNReal) * ENNReal.ofReal (((2 : ℝ) ^ M)⁻¹) := by simp
    _ = 1 := by
      rw [hcard]
      have hcast : ((2 ^ M : ℕ) : ENNReal) = ENNReal.ofReal ((2 : ℝ) ^ M) := by
        rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]; norm_cast
      rw [hcast, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
        ENNReal.ofReal_one]

theorem volume_kakeyaSet_inter_strip_lt_top (M : ℕ) (σ : BinaryVertex → BinaryVertex) :
    MeasureTheory.volume (kakeyaSet M σ ∩ (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ)) < ⊤ :=
  (volume_kakeyaSet_inter_strip_le_one M σ).trans_lt ENNReal.one_lt_top

theorem volume_real_kakeyaSet_inter_strip_le_one (M : ℕ) (σ : BinaryVertex → BinaryVertex) :
    MeasureTheory.volume.real (kakeyaSet M σ ∩ (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ)) ≤ 1 := by
  rw [MeasureTheory.measureReal_def]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (volume_kakeyaSet_inter_strip_le_one M σ)

/-- Intersecting $K_\sigma$ with the open strip $(1, 2) \times \mathbb{R}$ gives the same planar
Lebesgue measure as intersecting with the closed strip $[1, 2] \times \mathbb{R}$. -/
theorem volume_kakeyaSet_inter_open_strip_eq (M : ℕ) (σ : BinaryVertex → BinaryVertex) :
    MeasureTheory.volume (kakeyaSet M σ ∩ (Set.Ioo (1 : ℝ) 2 ×ˢ Set.univ)) =
      MeasureTheory.volume (kakeyaSet M σ ∩ (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ)) := by
  apply le_antisymm
  · exact MeasureTheory.measure_mono
      (Set.inter_subset_inter_right _ (Set.prod_mono Set.Ioo_subset_Icc_self Set.Subset.rfl))
  · have hsub : kakeyaSet M σ ∩ (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ) ⊆
        (kakeyaSet M σ ∩ (Set.Ioo (1 : ℝ) 2 ×ˢ Set.univ)) ∪
          (({(1 : ℝ), 2} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) := by
      rintro ⟨x, y⟩ ⟨hk, ⟨hx1, hx2⟩, _⟩
      by_cases hbd : x = 1 ∨ x = 2
      · exact Or.inr ⟨hbd, trivial⟩
      · push Not at hbd
        exact Or.inl ⟨hk, ⟨lt_of_le_of_ne hx1 hbd.1.symm, lt_of_le_of_ne hx2 hbd.2⟩, trivial⟩
    have hnull_12 : MeasureTheory.volume ({(1 : ℝ), 2} : Set ℝ) = 0 := by
      rw [← Set.singleton_union]
      exact le_antisymm ((MeasureTheory.measure_union_le _ _).trans (by simp)) zero_le
    have hnull_lines :
        MeasureTheory.volume (({(1 : ℝ), 2} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = 0 := by
      change MeasureTheory.volume.prod MeasureTheory.volume _ = 0
      rw [MeasureTheory.Measure.prod_prod, hnull_12, zero_mul]
    calc
      MeasureTheory.volume (kakeyaSet M σ ∩ (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ)) ≤
          MeasureTheory.volume (kakeyaSet M σ ∩ (Set.Ioo (1 : ℝ) 2 ×ˢ Set.univ)) +
            MeasureTheory.volume (({(1 : ℝ), 2} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) :=
        (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
      _ = MeasureTheory.volume (kakeyaSet M σ ∩ (Set.Ioo (1 : ℝ) 2 ×ˢ Set.univ)) := by
        rw [hnull_lines, add_zero]

/-- Real-valued equality between open-strip and closed-strip Lebesgue measures of $K_\sigma$. -/
theorem volume_real_kakeyaSet_inter_open_strip_eq (M : ℕ) (σ : BinaryVertex → BinaryVertex) :
    MeasureTheory.volume.real (kakeyaSet M σ ∩ (Set.Ioo (1 : ℝ) 2 ×ˢ Set.univ)) =
      MeasureTheory.volume.real (kakeyaSet M σ ∩ (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ)) := by
  simp only [MeasureTheory.measureReal_def, volume_kakeyaSet_inter_open_strip_eq]

/-- The overlap count $\gamma$: the number of vertices $v \in \mathscr{B}_M$ whose parallelogram
$\rho_v$ meets at least one distinct parallelogram $\rho_w$ ($w \in \mathscr{B}_M$, $w \ne v$) in a
set of positive planar Lebesgue measure. -/
noncomputable def overlapCount (M : ℕ) (σ : BinaryVertex → BinaryVertex) : ℕ :=
  {v ∈ binaryTreeLevel M | ∃ w ∈ binaryTreeLevel M, w ≠ v ∧
    0 < MeasureTheory.volume (parallelogram M σ v ∩ parallelogram M σ w)}.ncard

theorem overlapCount_def (M : ℕ) (σ : BinaryVertex → BinaryVertex) :
    overlapCount M σ =
      {v ∈ binaryTreeLevel M | ∃ w ∈ binaryTreeLevel M, w ≠ v ∧
        0 < MeasureTheory.volume (parallelogram M σ v ∩ parallelogram M σ w)}.ncard := rfl

theorem overlapCount_le_two_pow (M : ℕ) (σ : BinaryVertex → BinaryVertex) :
    overlapCount M σ ≤ 2 ^ M := by
  rw [overlapCount_def, ← ncard_binaryTreeLevel M]
  exact Set.ncard_le_ncard (fun _ hv ↦ hv.1) (Set.toFinite (binaryTreeLevel M))

theorem overlapCount_congr_level {M : ℕ} {σ₁ σ₂ : BinaryVertex → BinaryVertex}
    (h : ∀ v ∈ binaryTreeLevel M, σ₁ v = σ₂ v) :
    overlapCount M σ₁ = overlapCount M σ₂ := by
  rw [overlapCount_def, overlapCount_def]; congr 1; ext v; simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hv ↦ ⟨fun ⟨w, hw, hne, hpos⟩ ↦ ⟨w, hw, hne, ?_⟩,
    fun ⟨w, hw, hne, hpos⟩ ↦ ⟨w, hw, hne, ?_⟩⟩
  · rwa [← parallelogram_congr (h v hv), ← parallelogram_congr (h w hw)]
  · rwa [parallelogram_congr (h v hv), parallelogram_congr (h w hw)]

theorem overlapCount_congr_trunc {M : ℕ} {σ₁ σ₂ : BinaryVertex → BinaryVertex}
    (h : ∀ v ∈ binaryTreeTrunc M, σ₁ v = σ₂ v) :
    overlapCount M σ₁ = overlapCount M σ₂ :=
  overlapCount_congr_level fun v hv ↦
    h v (mem_binaryTreeTrunc_iff.mpr (mem_binaryTreeLevel_iff.mp hv).le)

/-- Planar strip measure lower bound: $|K_\sigma \cap ([1, 2] \times \mathbb{R})| \ge 1 - \gamma
2^{-M}$, proved by summing the `2 ^ M - overlapCount M σ` pairwise a.e.-disjoint parallelograms. -/
theorem volume_real_kakeyaSet_inter_strip_ge (M : ℕ) (σ : BinaryVertex → BinaryVertex) :
    1 - (overlapCount M σ : ℝ) * ((2 : ℝ) ^ M)⁻¹ ≤
      MeasureTheory.volume.real (kakeyaSet M σ ∩ (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ)) := by
  classical
  let O : Set BinaryVertex := {v ∈ binaryTreeLevel M | ∃ w ∈ binaryTreeLevel M, w ≠ v ∧
    0 < MeasureTheory.volume (parallelogram M σ v ∩ parallelogram M σ w)}
  let G : Set BinaryVertex := {v ∈ binaryTreeLevel M | ∀ w ∈ binaryTreeLevel M, w ≠ v →
    MeasureTheory.volume (parallelogram M σ v ∩ parallelogram M σ w) = 0}
  have hfin_level : (binaryTreeLevel M).Finite := Set.toFinite (binaryTreeLevel M)
  have hO_fin : O.Finite := hfin_level.subset fun _ hv ↦ hv.1
  have hG_fin : G.Finite := hfin_level.subset fun _ hv ↦ hv.1
  have hGO_disj : Disjoint G O := by
    rw [Set.disjoint_left]; rintro v ⟨_, hGv⟩ ⟨_, w, hw, hne, hpos⟩
    exact absurd (hGv w hw hne) hpos.ne'
  have hGO_union : G ∪ O = binaryTreeLevel M := by
    ext v; simp only [G, O, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ ?_⟩
    by_cases hex : ∃ w ∈ binaryTreeLevel M, w ≠ v ∧
        0 < MeasureTheory.volume (parallelogram M σ v ∩ parallelogram M σ w)
    · exact Or.inr ⟨hv, hex⟩
    · push Not at hex; exact Or.inl ⟨hv, fun w hw hne ↦ nonpos_iff_eq_zero.mp (hex w hw hne)⟩
  have hcard_sum : G.ncard + overlapCount M σ = 2 ^ M := by
    change G.ncard + O.ncard = 2 ^ M
    rw [← Set.ncard_union_eq hGO_disj hG_fin hO_fin, hGO_union, ncard_binaryTreeLevel]
  let S : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) 2 ×ˢ Set.univ
  let E : BinaryVertex → Set (ℝ × ℝ) := fun v ↦ parallelogram M σ v ∩ S
  let GF := hG_fin.toFinset
  have hGF_card : GF.card = G.ncard := (Set.ncard_eq_toFinset_card G hG_fin).symm
  have hae : Set.Pairwise (GF : Set BinaryVertex)
      (fun u w ↦ MeasureTheory.AEDisjoint MeasureTheory.volume (E u) (E w)) := by
    intro u hu w hw huw
    have huG : u ∈ G := (hG_fin.mem_toFinset).mp hu
    have hwG : w ∈ G := (hG_fin.mem_toFinset).mp hw
    exact MeasureTheory.measure_mono_null
      (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left)
      (huG.2 w hwG.1 huw.symm)
  have hmble : ∀ v ∈ GF, MeasureTheory.NullMeasurableSet (E v) MeasureTheory.volume := fun v _ ↦
    ((measurableSet_parallelogram M σ v).inter
      (measurableSet_Icc.prod MeasurableSet.univ)).nullMeasurableSet
  have hsub : (⋃ v ∈ GF, E v) ⊆ kakeyaSet M σ ∩ S := by
    intro p hp; simp only [GF, E, Set.mem_iUnion, Set.Finite.mem_toFinset] at hp
    obtain ⟨v, hvG, hpv, hpS⟩ := hp
    exact ⟨mem_kakeyaSet_iff.mpr ⟨v, hvG.1, hpv⟩, hpS⟩
  have hvol_ge : (G.ncard : ENNReal) * ENNReal.ofReal (((2 : ℝ) ^ M)⁻¹) ≤
      MeasureTheory.volume (kakeyaSet M σ ∩ S) := by
    calc
      (G.ncard : ENNReal) * ENNReal.ofReal (((2 : ℝ) ^ M)⁻¹) =
          ∑ _v ∈ GF, ENNReal.ofReal (((2 : ℝ) ^ M)⁻¹) := by simp [hGF_card]
      _ = ∑ v ∈ GF, MeasureTheory.volume (E v) :=
          Finset.sum_congr rfl fun v _ ↦ (volume_parallelogram_inter_strip M σ v).symm
      _ = MeasureTheory.volume (⋃ v ∈ GF, E v) :=
          (MeasureTheory.measure_biUnion_finset₀ hae hmble).symm
      _ ≤ MeasureTheory.volume (kakeyaSet M σ ∩ S) := MeasureTheory.measure_mono hsub
  have hreal_ge := ENNReal.toReal_mono (volume_kakeyaSet_inter_strip_lt_top M σ).ne hvol_ge
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at hreal_ge
  have hG_real : (G.ncard : ℝ) = (2 : ℝ) ^ M - (overlapCount M σ : ℝ) := by
    have hcast : (G.ncard : ℝ) + (overlapCount M σ : ℝ) = (2 : ℝ) ^ M := by
      exact_mod_cast hcard_sum
    linarith
  have hpow_ne : (2 : ℝ) ^ M ≠ 0 := by positivity
  have hlhs : (G.ncard : ℝ) * ((2 : ℝ) ^ M)⁻¹ =
      1 - (overlapCount M σ : ℝ) * ((2 : ℝ) ^ M)⁻¹ := by
    rw [hG_real, sub_mul, mul_inv_cancel₀ hpow_ne]
  rw [MeasureTheory.measureReal_def, ← hlhs]; exact hreal_ge

/-- Open-strip version of the area lower bound:
$|K_\sigma \cap ((1, 2) \times \mathbb{R})| \ge 1 - \gamma 2^{-M}$. -/
theorem volume_real_kakeyaSet_inter_open_strip_ge (M : ℕ) (σ : BinaryVertex → BinaryVertex) :
    1 - (overlapCount M σ : ℝ) * ((2 : ℝ) ^ M)⁻¹ ≤
      MeasureTheory.volume.real (kakeyaSet M σ ∩ (Set.Ioo (1 : ℝ) 2 ×ˢ Set.univ)) := by
  rw [volume_real_kakeyaSet_inter_open_strip_eq]
  exact volume_real_kakeyaSet_inter_strip_ge M σ

private lemma volume_affine_graph_eq_zero (a m : ℝ) :
    MeasureTheory.volume {p : ℝ × ℝ | p.2 = a + m * p.1} = 0 := by
  let L : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 = a + m * p.1}
  have hL : MeasurableSet L :=
    (isClosed_eq continuous_snd
      (continuous_const.add (continuous_const.mul continuous_fst))).measurableSet
  change MeasureTheory.volume.prod MeasureTheory.volume L = 0
  rw [MeasureTheory.Measure.prod_apply hL]
  have hsec : ∀ x : ℝ, MeasureTheory.volume (Prod.mk x ⁻¹' L) = 0 := fun x ↦ by
    have hpre : Prod.mk x ⁻¹' L = {a + m * x} := by ext y; simp [L]
    rw [hpre, Real.volume_singleton]
  simp [hsec]

/-- Geometric crossing criterion: if $u, v \in \mathscr{B}_M$ satisfy `dyadicNat u < dyadicNat v`
and $|\rho_u \cap \rho_v| > 0$, then the vertical separation between the top of $\rho_u$ and the
bottom of $\rho_v$ on the $y$-axis is strictly less than twice their slope difference. -/
theorem dyadicValue_sub_lt_of_volume_inter_pos {M : ℕ} {σ : BinaryVertex → BinaryVertex}
    {u v : BinaryVertex} (hu : u ∈ binaryTreeLevel M) (hv : v ∈ binaryTreeLevel M)
    (huv : dyadicNat u < dyadicNat v)
    (hpos : 0 < MeasureTheory.volume (parallelogram M σ u ∩ parallelogram M σ v)) :
    dyadicValue v - (dyadicValue u + ((2 : ℝ) ^ M)⁻¹) <
      2 * (dyadicValue (σ u) - dyadicValue (σ v)) := by
  by_contra hnot; push Not at hnot
  have hhu : height u = M := mem_binaryTreeLevel_iff.mp hu
  have hhv : height v = M := mem_binaryTreeLevel_iff.mp hv
  have hgap_nonneg : 0 ≤ dyadicValue v - (dyadicValue u + ((2 : ℝ) ^ M)⁻¹) := by
    rw [dyadicValue_eq_dyadicNat_div, dyadicValue_eq_dyadicNat_div, hhu, hhv]
    have hle_real : (dyadicNat u : ℝ) + 1 ≤ (dyadicNat v : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt huv
    have hmul := mul_le_mul_of_nonneg_right hle_real (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ M)⁻¹)
    linarith
  let Δ₀ := dyadicValue v - (dyadicValue u + ((2 : ℝ) ^ M)⁻¹)
  let Δm := dyadicValue (σ u) - dyadicValue (σ v)
  have hsub_null : parallelogram M σ u ∩ parallelogram M σ v ⊆
      (({(2 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) ∪
        {p : ℝ × ℝ | p.2 = dyadicValue v + dyadicValue (σ v) * p.1} := by
    rintro ⟨x, y⟩ ⟨hpu, hpv⟩; rw [mem_parallelogram_iff] at hpu hpv
    rcases hpu with ⟨hx0, hx2, _, hy_hi⟩; rcases hpv with ⟨_, _, hy_lo, _⟩
    have hcross : Δ₀ ≤ Δm * x := by dsimp [Δ₀, Δm] at *; linarith
    rcases eq_or_lt_of_le hx2 with rfl | hx_lt2
    · exact Or.inl ⟨rfl, trivial⟩
    · rcases le_or_gt Δm 0 with hΔm_le | hΔm_pos
      · have hmx_le : Δm * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hΔm_le hx0
        have hΔ0_zero : Δ₀ = 0 := le_antisymm (hcross.trans hmx_le) hgap_nonneg
        have hmx_zero : Δm * x = 0 := le_antisymm hmx_le (hΔ0_zero ▸ hcross)
        have hy_eq : y = dyadicValue v + dyadicValue (σ v) * x := by
          dsimp [Δ₀, Δm] at hΔ0_zero hmx_zero hy_hi hy_lo; linarith
        exact Or.inr hy_eq
      · have hbad : Δm * x < 2 * Δm := by dsimp at hx_lt2; nlinarith
        exact False.elim (by linarith)
  have hnull_line2 : MeasureTheory.volume (({(2 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = 0 := by
    change MeasureTheory.volume.prod MeasureTheory.volume _ = 0
    rw [MeasureTheory.Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hnull_union : MeasureTheory.volume
      ((({(2 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) ∪
        {p : ℝ × ℝ | p.2 = dyadicValue v + dyadicValue (σ v) * p.1}) = 0 := by
    refine le_antisymm ((MeasureTheory.measure_union_le _ _).trans ?_) zero_le
    rw [hnull_line2, volume_affine_graph_eq_zero, add_zero]
  exact hpos.ne' (MeasureTheory.measure_mono_null hsub_null hnull_union)

/-- Integer-index form of the crossing inequality: if $u, v \in \mathscr{B}_M$ satisfy
`dyadicNat u < dyadicNat v` and $|\rho_u \cap \rho_v| > 0$, then
`dyadicNat v - dyadicNat u - 1 < 2 * 2 ^ M * (dyadicValue (σ u) - dyadicValue (σ v))`. -/
theorem dyadicNat_sub_lt_of_volume_inter_pos {M : ℕ} {σ : BinaryVertex → BinaryVertex}
    {u v : BinaryVertex} (hu : u ∈ binaryTreeLevel M) (hv : v ∈ binaryTreeLevel M)
    (huv : dyadicNat u < dyadicNat v)
    (hpos : 0 < MeasureTheory.volume (parallelogram M σ u ∩ parallelogram M σ v)) :
    (dyadicNat v : ℝ) - (dyadicNat u : ℝ) - 1 <
      2 * (2 : ℝ) ^ M * (dyadicValue (σ u) - dyadicValue (σ v)) := by
  have hlt := dyadicValue_sub_lt_of_volume_inter_pos hu hv huv hpos
  have hhu : height u = M := mem_binaryTreeLevel_iff.mp hu
  have hhv : height v = M := mem_binaryTreeLevel_iff.mp hv
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hmul := mul_lt_mul_of_pos_left hlt hpow_pos
  have hlhs : (2 : ℝ) ^ M * (dyadicValue v - (dyadicValue u + ((2 : ℝ) ^ M)⁻¹)) =
      (dyadicNat v : ℝ) - (dyadicNat u : ℝ) - 1 := by
    rw [dyadicValue_eq_dyadicNat_div, dyadicValue_eq_dyadicNat_div, hhu, hhv]
    field_simp [hpow_pos.ne']; ring
  linarith

/-- Parallel parallelograms at distinct vertices on level $\mathscr{B}_M$ intersect in planar
Lebesgue measure zero. -/
theorem volume_parallelogram_inter_eq_zero_of_dyadicValue_eq {M : ℕ}
    {σ : BinaryVertex → BinaryVertex} {u v : BinaryVertex}
    (hu : u ∈ binaryTreeLevel M) (hv : v ∈ binaryTreeLevel M) (hne : u ≠ v)
    (hslope : dyadicValue (σ u) = dyadicValue (σ v)) :
    MeasureTheory.volume (parallelogram M σ u ∩ parallelogram M σ v) = 0 := by
  by_contra hpos_ne
  have hpos : 0 < MeasureTheory.volume (parallelogram M σ u ∩ parallelogram M σ v) :=
    pos_iff_ne_zero.mpr hpos_ne
  have hnat_ne : dyadicNat u ≠ dyadicNat v :=
    fun h ↦ hne ((dyadicNat_eq_iff_of_mem_level hu hv).mp h)
  rcases lt_or_gt_of_ne hnat_ne with hlt | hgt
  · have hbad := dyadicNat_sub_lt_of_volume_inter_pos hu hv hlt hpos
    rw [hslope, sub_self, mul_zero] at hbad
    have hle : (dyadicNat u : ℝ) + 1 ≤ (dyadicNat v : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · rw [Set.inter_comm] at hpos
    have hbad := dyadicNat_sub_lt_of_volume_inter_pos hv hu hgt hpos
    rw [hslope, sub_self, mul_zero] at hbad
    have hle : (dyadicNat v : ℝ) + 1 ≤ (dyadicNat u : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith

/-! ### 4. Directional Maximal Operator $M_\Omega$ -/

/-- Predicate stating that `R ⊆ ℝ × ℝ` is a closed Euclidean rectangle of positive side lengths
`0 < w ≤ l` whose longest-side direction `(1, m) / √(1 + m^2)` has slope `m ∈ Ω`. -/
def IsRectangleWithSlope (Ω : Set ℝ) (R : Set (ℝ × ℝ)) : Prop :=
  ∃ (p₀ : ℝ × ℝ) (m l w : ℝ),
    m ∈ Ω ∧ 0 < w ∧ w ≤ l ∧
    let s := Real.sqrt (1 + m ^ 2)
    R = (fun q : ℝ × ℝ ↦ (p₀.1 + (q.1 - m * q.2) / s, p₀.2 + (m * q.1 + q.2) / s)) ''
      (Set.Icc 0 l ×ˢ Set.Icc 0 w)

theorem isRectangleWithSlope_def (Ω : Set ℝ) (R : Set (ℝ × ℝ)) :
    IsRectangleWithSlope Ω R ↔
      ∃ (p₀ : ℝ × ℝ) (m l w : ℝ),
        m ∈ Ω ∧ 0 < w ∧ w ≤ l ∧
        let s := Real.sqrt (1 + m ^ 2)
        R = (fun q : ℝ × ℝ ↦ (p₀.1 + (q.1 - m * q.2) / s, p₀.2 + (m * q.1 + q.2) / s)) ''
          (Set.Icc 0 l ×ˢ Set.Icc 0 w) := Iff.rfl

theorem IsRectangleWithSlope.mono {Ω₁ Ω₂ : Set ℝ} {R : Set (ℝ × ℝ)}
    (hΩ : Ω₁ ⊆ Ω₂) (hR : IsRectangleWithSlope Ω₁ R) : IsRectangleWithSlope Ω₂ R := by
  obtain ⟨p₀, m, l, w, hm, hw, hwl, hReq⟩ := hR
  exact ⟨p₀, m, l, w, hΩ hm, hw, hwl, hReq⟩

/-- Every rectangle satisfying `IsRectangleWithSlope Ω R` is compact. -/
theorem IsRectangleWithSlope.isCompact {Ω : Set ℝ} {R : Set (ℝ × ℝ)}
    (hR : IsRectangleWithSlope Ω R) : IsCompact R := by
  obtain ⟨p₀, m, l, w, _, _, _, rfl⟩ := hR
  have hcont : Continuous (fun q : ℝ × ℝ ↦
      (p₀.1 + (q.1 - m * q.2) / Real.sqrt (1 + m ^ 2),
       p₀.2 + (m * q.1 + q.2) / Real.sqrt (1 + m ^ 2))) := by fun_prop
  exact (isCompact_Icc.prod isCompact_Icc).image hcont

/-- Every rectangle satisfying `IsRectangleWithSlope Ω R` is Lebesgue measurable. -/
theorem IsRectangleWithSlope.measurableSet {Ω : Set ℝ} {R : Set (ℝ × ℝ)}
    (hR : IsRectangleWithSlope Ω R) : MeasurableSet R := hR.isCompact.isClosed.measurableSet

/-- Every rectangle satisfying `IsRectangleWithSlope Ω R` has finite planar Lebesgue measure. -/
theorem IsRectangleWithSlope.volume_lt_top {Ω : Set ℝ} {R : Set (ℝ × ℝ)}
    (hR : IsRectangleWithSlope Ω R) : MeasureTheory.volume R < ⊤ := hR.isCompact.measure_lt_top

/-- Every rectangle satisfying `IsRectangleWithSlope Ω R` has strictly positive planar Lebesgue
measure. -/
theorem IsRectangleWithSlope.volume_pos {Ω : Set ℝ} {R : Set (ℝ × ℝ)}
    (hR : IsRectangleWithSlope Ω R) : 0 < MeasureTheory.volume R := by
  obtain ⟨p₀, m, l, w, _, hw, hwl, rfl⟩ := hR
  have hl : 0 < l := hw.trans_le hwl
  let s := Real.sqrt (1 + m ^ 2)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs_sq : s ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (p₀.1 + (q.1 - m * q.2) / s, p₀.2 + (m * q.1 + q.2) / s)
  let Ψ : ℝ × ℝ → ℝ × ℝ :=
    fun p ↦ (((p.1 - p₀.1) + m * (p.2 - p₀.2)) / s, (-m * (p.1 - p₀.1) + (p.2 - p₀.2)) / s)
  have hΨ_cont : Continuous Ψ := by dsimp [Ψ]; fun_prop
  have hΦΨ : ∀ p : ℝ × ℝ, Φ (Ψ p) = p := fun p ↦ by
    ext <;> { dsimp [Φ, Ψ]; field_simp [hs_ne]; ring_nf; rw [hs_sq]; ring }
  have hΨΦ : ∀ q : ℝ × ℝ, Ψ (Φ q) = q := fun q ↦ by
    ext <;> { dsimp [Φ, Ψ]; field_simp [hs_ne]; ring_nf; rw [hs_sq]; ring }
  let U : Set (ℝ × ℝ) := Ψ ⁻¹' (Set.Ioo 0 l ×ˢ Set.Ioo 0 w)
  have hU_open : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).preimage hΨ_cont
  have hU_ne : U.Nonempty := ⟨Φ (l / 2, w / 2), by
    simp only [U, Set.mem_preimage, hΨΦ, Set.mem_prod, Set.mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hU_sub : U ⊆ Φ '' (Set.Icc 0 l ×ˢ Set.Icc 0 w) := fun p hp ↦
    ⟨Ψ p, (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self) hp, hΦΨ p⟩
  exact (hU_open.measure_pos MeasureTheory.volume hU_ne).trans_le
    (MeasureTheory.measure_mono hU_sub)

/-- Axis-aligned rectangles `[p₀.1, p₀.1 + l] × [p₀.2, p₀.2 + w]` with `0 < w ≤ l` have slope
`0 ∈ Ω` and planar Lebesgue measure `l * w`. -/
theorem isRectangleWithSlope_axisAligned {Ω : Set ℝ} (h0 : (0 : ℝ) ∈ Ω)
    (p₀ : ℝ × ℝ) {l w : ℝ} (hw : 0 < w) (hwl : w ≤ l) :
    IsRectangleWithSlope Ω (Set.Icc p₀.1 (p₀.1 + l) ×ˢ Set.Icc p₀.2 (p₀.2 + w)) ∧
      MeasureTheory.volume (Set.Icc p₀.1 (p₀.1 + l) ×ˢ Set.Icc p₀.2 (p₀.2 + w)) =
        ENNReal.ofReal (l * w) := by
  refine ⟨⟨p₀, 0, l, w, h0, hw, hwl, ?_⟩, ?_⟩
  · ext ⟨x, y⟩
    simp only [sq, zero_mul, add_zero, Real.sqrt_one, sub_zero, div_one, zero_add,
      Set.mem_prod, Set.mem_Icc, Set.mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      exact ⟨x - p₀.1, y - p₀.2, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        by ring, by ring⟩
    · rintro ⟨q₁, q₂, ⟨⟨hq1_0, hq1_l⟩, ⟨hq2_0, hq2_w⟩⟩, rfl, rfl⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · change MeasureTheory.volume.prod MeasureTheory.volume _ = _
    rw [MeasureTheory.Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, add_sub_cancel_left,
      add_sub_cancel_left, ← ENNReal.ofReal_mul (hw.trans_le hwl).le]

/-- Whenever `Ω` is nonempty, every point `x : ℝ × ℝ` belongs to at least one rectangle with slope
in `Ω`. -/
theorem exists_isRectangleWithSlope_mem {Ω : Set ℝ} (hΩ : Ω.Nonempty) (x : ℝ × ℝ) :
    ∃ R : Set (ℝ × ℝ), IsRectangleWithSlope Ω R ∧ x ∈ R := by
  obtain ⟨m, hm⟩ := hΩ; let s := Real.sqrt (1 + m ^ 2)
  refine ⟨(fun q : ℝ × ℝ ↦ (x.1 + (q.1 - m * q.2) / s, x.2 + (m * q.1 + q.2) / s)) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1),
    ⟨x, m, 1, 1, hm, zero_lt_one, le_rfl, rfl⟩,
    ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, by simp⟩⟩

/-- The directional maximal operator
$M_\Omega f(x) = \sup_{x \in R} \frac{1}{|R|} \int_R |f(y)| \, dy$ over all rectangles $R \subset
\mathbb{R}^2$ containing $x$ whose longest side has slope in $\Omega$. -/
noncomputable def directionalMaximalOp (Ω : Set ℝ) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ENNReal :=
  ⨆ R ∈ {R : Set (ℝ × ℝ) | IsRectangleWithSlope Ω R ∧ x ∈ R},
    (MeasureTheory.volume R)⁻¹ * ∫⁻ y in R, ENNReal.ofReal |f y|

theorem directionalMaximalOp_def (Ω : Set ℝ) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    directionalMaximalOp Ω f x =
      ⨆ R ∈ {R : Set (ℝ × ℝ) | IsRectangleWithSlope Ω R ∧ x ∈ R},
        (MeasureTheory.volume R)⁻¹ * ∫⁻ y in R, ENNReal.ofReal |f y| := rfl

/-- Monotonicity of the directional maximal operator $M_\Omega$ with respect to the slope set
$\Omega$. -/
theorem directionalMaximalOp_mono_set {Ω₁ Ω₂ : Set ℝ} (hΩ : Ω₁ ⊆ Ω₂)
    (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    directionalMaximalOp Ω₁ f x ≤ directionalMaximalOp Ω₂ f x := by
  rw [directionalMaximalOp_def, directionalMaximalOp_def]
  exact biSup_mono fun _ ⟨hR, hx⟩ ↦ ⟨hR.mono hΩ, hx⟩

/-- Pointwise monotonicity of $M_\Omega$ in `|f|`. -/
theorem directionalMaximalOp_mono_fun (Ω : Set ℝ) {f g : ℝ × ℝ → ℝ}
    (hfg : ∀ y, |f y| ≤ |g y|) (x : ℝ × ℝ) :
    directionalMaximalOp Ω f x ≤ directionalMaximalOp Ω g x := by
  rw [directionalMaximalOp_def, directionalMaximalOp_def]
  exact iSup₂_le fun R hR ↦ le_iSup₂_of_le R hR (mul_le_mul_of_nonneg_left
    (MeasureTheory.lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hfg y)) zero_le)

/-- On any nonempty direction set `Ω`, the directional maximal operator reproduces `|c|` on any
constant function `fun _ ↦ c`. -/
theorem directionalMaximalOp_const {Ω : Set ℝ} (hΩ : Ω.Nonempty) (c : ℝ) (x : ℝ × ℝ) :
    directionalMaximalOp Ω (fun _ ↦ c) x = ENNReal.ofReal |c| := by
  have havg : ∀ R : Set (ℝ × ℝ), IsRectangleWithSlope Ω R →
      (MeasureTheory.volume R)⁻¹ * (∫⁻ _y in R, ENNReal.ofReal |c|) = ENNReal.ofReal |c| := by
    intro R hR
    rw [MeasureTheory.setLIntegral_const, mul_comm (ENNReal.ofReal |c|), ← mul_assoc,
      ENNReal.inv_mul_cancel hR.volume_pos.ne' hR.volume_lt_top.ne, one_mul]
  rw [directionalMaximalOp_def]
  refine le_antisymm (iSup₂_le fun R ⟨hR, _⟩ ↦ (havg R hR).le) ?_
  obtain ⟨R₀, hR₀, hx₀⟩ := exists_isRectangleWithSlope_mem hΩ x
  exact le_iSup₂_of_le R₀ ⟨hR₀, hx₀⟩ (havg R₀ hR₀).symm.le

end Papers.arxiv_2409_12280

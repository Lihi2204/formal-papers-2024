/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Ma, Jianfeng Wang, Guang Li, Sandi
   Klavžar, "On $\ell$-distance-balancedness of cubic Cayley graphs of dihedral groups",
   arXiv:2412.18893v1, https://arxiv.org/abs/2412.18893v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18893.DihedralBasic
public import Papers.arxiv_2412_18893.TypeOneDistances
public import Papers.arxiv_2412_18893.Examples
public import PaperLib.Combinatorics.SimpleGraph.HighlyDistanceBalanced

/-!
# Main Theorems: High Distance-Balancedness of Cubic Dihedral Cayley Graphs

This module completes the proofs of Theorems 1 and 2 from Gang Ma, Jianfeng Wang, Guang Li, and
Sandi Klavžar, *On $\ell$-distance-balancedness of cubic Cayley graphs of dihedral groups*,
`arXiv:2412.18893`:

1. **Theorem 1 (`cayleyTypeOne_isHighlyDistanceBalanced`)**:
   For every $n \ge 1$ and $r \in \mathbb{N}$ (in particular every $0 \le r \le n - 1$ and every
   cubic case $n \ge 3$), the Cayley graph $\mathrm{Cay}(D_n; S_1)$ with
   $S_1 = \{a, a^{n-1}, ba^r\}$ is highly distance-balanced, combining vertex-transitivity
   (`SimpleGraph.mulCayley.isHighlyDistanceBalanced_iff`) with Claims 1 and 2 from
   `Papers.«arxiv-2412.18893».TypeOneDistances`.
2. **Dihedral scaling automorphism and graph isomorphism (`dihedralScaleAut`,
   `typeOneTypeTwoIso`, `exists_typeOneTypeTwoIso`)**:
   For $1 \le k < n / 2$ with $\gcd(k, n) = 1$, scaling exponents by $k$ modulo $n$ defines a
   group automorphism $\theta : D_n \xrightarrow{\sim} D_n$ sending $a^i \mapsto a^{ik}$ and
   $ba^i \mapsto ba^{ik}$ and inducing a graph isomorphism
   $\mathrm{Cay}(D_n; S_1) \xrightarrow{\sim} \mathrm{Cay}(D_n; S_2)$ onto
   $S_2 = \{a^k, a^{n-k}, ba^t\}$ once $r \in [n]_0$ is chosen with $t \equiv kr \pmod n$.
3. **Theorem 2 (`cayleyTypeTwo_isHighlyDistanceBalanced`)**:
   For $1 \le k < n / 2$, $\gcd(k, n) = 1$, and $t \in \mathbb{N}$ (in particular
   $0 \le t \le n - 1$), $\mathrm{Cay}(D_n; S_2)$ is highly distance-balanced by isomorphism
   transport from Theorem 1.
4. **Concrete instantiations**:
   The Figure 1 cubic Cayley graphs on $D_6$ and $D_7$ are highly distance-balanced, while the
   Section 3 examples on $D_9$, $A_4$, and $S_4$ are not highly distance-balanced.

## Main declarations

* `Papers.«arxiv-2412.18893».cayleyTypeOne_isHighlyDistanceBalanced`: Theorem 1
  (`\ref{T:Cayley-cubic1}`).
* `Papers.«arxiv-2412.18893».dihedralScaleAut`, `Papers.«arxiv-2412.18893».dihedralScaleAut_r`,
  `Papers.«arxiv-2412.18893».dihedralScaleAut_sr`,
  `Papers.«arxiv-2412.18893».dihedralScaleAut_aGen_pow`,
  `Papers.«arxiv-2412.18893».dihedralScaleAut_bGen_mul_aGen_pow`,
  `Papers.«arxiv-2412.18893».dihedralScaleAut_image_typeOneGenSet`.
* `Papers.«arxiv-2412.18893».typeOneTypeTwoIso`, `Papers.«arxiv-2412.18893».typeOneTypeTwoIso_r`,
  `Papers.«arxiv-2412.18893».typeOneTypeTwoIso_sr`,
  `Papers.«arxiv-2412.18893».typeOneTypeTwoIso_mapEdge_r_add`,
  `Papers.«arxiv-2412.18893».typeOneTypeTwoIso_mapEdge_sr_add`,
  `Papers.«arxiv-2412.18893».typeOneTypeTwoIso_mapEdge_r_sr`,
  `Papers.«arxiv-2412.18893».exists_mul_mod_eq`,
  `Papers.«arxiv-2412.18893».exists_typeOneTypeTwoIso`.
* `Papers.«arxiv-2412.18893».cayleyTypeTwo_isHighlyDistanceBalanced`: Theorem 2
  (`\ref{T:Cayley-cubic2}`).
* `Papers.«arxiv-2412.18893».isHighlyDistanceBalanced_fig1D6Graph`,
  `Papers.«arxiv-2412.18893».isHighlyDistanceBalanced_fig1D7Graph`,
  `Papers.«arxiv-2412.18893».not_isHighlyDistanceBalanced_sec3D9`,
  `Papers.«arxiv-2412.18893».not_isHighlyDistanceBalanced_sec3A4`,
  `Papers.«arxiv-2412.18893».not_isHighlyDistanceBalanced_sec3S4`.

## Source correspondence

`main.tex` (`arXiv:2412.18893`):
* Theorem 1 (`\ref{T:Cayley-cubic1}`, `main.tex:109-112`, proof `main.tex:289-477`):
  `cayleyTypeOne_isHighlyDistanceBalanced`.
* Theorem 2 (`\ref{T:Cayley-cubic2}`, `main.tex:114-116`, proof `main.tex:481-498`):
  `dihedralScaleAut`, `typeOneTypeTwoIso`, `exists_mul_mod_eq`, `exists_typeOneTypeTwoIso`,
  `cayleyTypeTwo_isHighlyDistanceBalanced`.
* Figure 1 & Section 3 (`main.tex:118, 519, 527`): `isHighlyDistanceBalanced_fig1D6Graph`,
  `isHighlyDistanceBalanced_fig1D7Graph`, `not_isHighlyDistanceBalanced_sec3D9`,
  `not_isHighlyDistanceBalanced_sec3A4`, `not_isHighlyDistanceBalanced_sec3S4`.

-/

public section

namespace Papers.arxiv_2412_18893

open DihedralGroup SimpleGraph

/-! ### 1. Theorem 1: Type-One Dihedral Cayley Graphs -/

section TheoremOne

/-- For every `n ≥ 1` and `r : ℕ` (in particular every `0 ≤ r ≤ n - 1` and every cubic case
`n ≥ 3`), the Cayley graph $\mathrm{Cay}(D_n; S_1)$ with $S_1 = \{a, a^{n-1}, ba^r\}$ is highly
distance-balanced. -/
theorem cayleyTypeOne_isHighlyDistanceBalanced {n r : ℕ} (hn : 1 ≤ n) :
    (mulCayley (typeOneGenSet n r)).IsHighlyDistanceBalanced := by
  rw [mulCayley.isHighlyDistanceBalanced_iff]
  refine ⟨closure_typeOneGenSet_eq_top hn, fun y _ ↦ ?_⟩
  rcases y with s | s
  · exact cayleyTypeOne_claim1 hn s
  · exact cayleyTypeOne_claim2 hn s

end TheoremOne

/-! ### 2. Theorem 2: Isomorphism Reduction and Type-Two Dihedral Cayley Graphs -/

section TheoremTwo

/-- Exponent-scaling automorphism $\theta : D_n \xrightarrow{\sim} D_n$ defined by
$\theta(a^i) = a^{ik}$ and $\theta(ba^i) = ba^{ik}$ whenever $\gcd(k, n) = 1$. -/
@[expose] def dihedralScaleAut {n k : ℕ} (hcop : Nat.Coprime k n) :
    DihedralGroup n ≃* DihedralGroup n where
  toFun
    | DihedralGroup.r i => DihedralGroup.r (i * (k : ZMod n))
    | DihedralGroup.sr i => DihedralGroup.sr (i * (k : ZMod n))
  invFun
    | DihedralGroup.r i =>
        DihedralGroup.r (i * (((ZMod.unitOfCoprime k hcop)⁻¹ : (ZMod n)ˣ) : ZMod n))
    | DihedralGroup.sr i =>
        DihedralGroup.sr (i * (((ZMod.unitOfCoprime k hcop)⁻¹ : (ZMod n)ˣ) : ZMod n))
  left_inv x := by
    have hku : (k : ZMod n) * (((ZMod.unitOfCoprime k hcop)⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
      rw [← ZMod.coe_unitOfCoprime k hcop, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rcases x with i | i
    · dsimp only; rw [mul_assoc, hku, mul_one]
    · dsimp only; rw [mul_assoc, hku, mul_one]
  right_inv x := by
    have huk : (((ZMod.unitOfCoprime k hcop)⁻¹ : (ZMod n)ˣ) : ZMod n) * (k : ZMod n) = 1 := by
      rw [← ZMod.coe_unitOfCoprime k hcop, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rcases x with i | i
    · dsimp only; rw [mul_assoc, huk, mul_one]
    · dsimp only; rw [mul_assoc, huk, mul_one]
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j
    · simp only [DihedralGroup.r_mul_r]; congr 1; ring
    · simp only [DihedralGroup.r_mul_sr]; congr 1; ring
    · simp only [DihedralGroup.sr_mul_r]; congr 1; ring
    · simp only [DihedralGroup.sr_mul_sr]; congr 1; ring

/-- Action of `dihedralScaleAut` on rotation elements `DihedralGroup.r i`. -/
@[simp]
theorem dihedralScaleAut_r {n k : ℕ} (hcop : Nat.Coprime k n) (i : ZMod n) :
    dihedralScaleAut hcop (DihedralGroup.r i) = DihedralGroup.r (i * (k : ZMod n)) := rfl

/-- Action of `dihedralScaleAut` on reflection elements `DihedralGroup.sr i`. -/
@[simp]
theorem dihedralScaleAut_sr {n k : ℕ} (hcop : Nat.Coprime k n) (i : ZMod n) :
    dihedralScaleAut hcop (DihedralGroup.sr i) = DihedralGroup.sr (i * (k : ZMod n)) := rfl

/-- Natural-exponent action $\theta(a^i) = a^{ik}$ of `dihedralScaleAut` on rotations. -/
theorem dihedralScaleAut_aGen_pow {n k : ℕ} (hcop : Nat.Coprime k n) (i : ℕ) :
    dihedralScaleAut hcop (aGen n ^ i) = aGen n ^ (i * k) := by
  rw [aGen_pow, aGen_pow, dihedralScaleAut_r, Nat.cast_mul]

/-- Natural-exponent action $\theta(ba^i) = ba^{ik}$ of `dihedralScaleAut` on reflections. -/
theorem dihedralScaleAut_bGen_mul_aGen_pow {n k : ℕ} (hcop : Nat.Coprime k n) (i : ℕ) :
    dihedralScaleAut hcop (bGen n * aGen n ^ i) = bGen n * aGen n ^ (i * k) := by
  rw [bGen_mul_aGen_pow, bGen_mul_aGen_pow, dihedralScaleAut_sr, Nat.cast_mul]

/-- The scaling automorphism carries `typeOneGenSet n r` onto `typeTwoGenSet n k (k * r)`. -/
theorem dihedralScaleAut_image_typeOneGenSet {n k r : ℕ} [NeZero n] (hkn : k ≤ n)
    (hcop : Nat.Coprime k n) :
    (dihedralScaleAut hcop : DihedralGroup n → DihedralGroup n) '' typeOneGenSet n r =
      typeTwoGenSet n k (k * r) := by
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_typeOneGenSet_iff hn1] at hx
    rw [mem_typeTwoGenSet_iff hkn]
    rcases hx with rfl | rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simp))
    · refine Or.inr (Or.inr ?_)
      rw [dihedralScaleAut_sr, Nat.cast_mul, mul_comm]
  · intro hg
    rw [mem_typeTwoGenSet_iff hkn] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨DihedralGroup.r 1, (mem_typeOneGenSet_iff hn1 _).mpr (Or.inl rfl), by simp⟩
    · exact ⟨DihedralGroup.r (-1), (mem_typeOneGenSet_iff hn1 _).mpr (Or.inr (Or.inl rfl)),
        by simp⟩
    · refine ⟨DihedralGroup.sr (r : ZMod n),
        (mem_typeOneGenSet_iff hn1 _).mpr (Or.inr (Or.inr rfl)), ?_⟩
      rw [dihedralScaleAut_sr, Nat.cast_mul, mul_comm]

/-- Explicit graph isomorphism $\mathrm{Cay}(D_n; S_1) \xrightarrow{\sim} \mathrm{Cay}(D_n; S_2)$
for $S_1 = \{a, a^{n-1}, ba^r\}$ and $S_2 = \{a^k, a^{n-k}, ba^{kr}\}$. -/
@[expose] def typeOneTypeTwoIso {n k r : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n)
    (hcop : Nat.Coprime k n) :
    mulCayley (typeOneGenSet n r) ≃g mulCayley (typeTwoGenSet n k (k * r)) :=
  let _ : NeZero n := ⟨by omega⟩
  { toEquiv := (mulCayleyMulEquivIso (dihedralScaleAut hcop) (typeOneGenSet n r)).toEquiv
    map_rel_iff' := by
      have him := dihedralScaleAut_image_typeOneGenSet (r := r) (by omega) hcop
      intro u v
      have hrel :=
        (mulCayleyMulEquivIso (dihedralScaleAut hcop) (typeOneGenSet n r)).map_rel_iff'
          (a := u) (b := v)
      simpa only [him] using hrel }

/-- Action of `typeOneTypeTwoIso` on rotation vertices `DihedralGroup.r i`. -/
@[simp]
theorem typeOneTypeTwoIso_r {n k r : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n) (hcop : Nat.Coprime k n)
    (i : ZMod n) :
    typeOneTypeTwoIso (r := r) hk hkn hcop (DihedralGroup.r i) =
      DihedralGroup.r (i * (k : ZMod n)) := rfl

/-- Action of `typeOneTypeTwoIso` on reflection vertices `DihedralGroup.sr i`. -/
@[simp]
theorem typeOneTypeTwoIso_sr {n k r : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n) (hcop : Nat.Coprime k n)
    (i : ZMod n) :
    typeOneTypeTwoIso (r := r) hk hkn hcop (DihedralGroup.sr i) =
      DihedralGroup.sr (i * (k : ZMod n)) := rfl

/-- Edge-mapping identity $\phi(a^i a^{i+1}) = a^{ik} a^{(i+1)k} = \theta(a^i)\theta(a^{i+1})$
on rotation-cycle edges under `typeOneTypeTwoIso`. -/
theorem typeOneTypeTwoIso_mapEdge_r_add {n k r : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n)
    (hcop : Nat.Coprime k n) (i : ZMod n) :
    Sym2.map (typeOneTypeTwoIso (r := r) hk hkn hcop)
        s(DihedralGroup.r i, DihedralGroup.r (i + 1)) =
      s(DihedralGroup.r (i * (k : ZMod n)), DihedralGroup.r ((i + 1) * (k : ZMod n))) := rfl

/-- Edge-mapping identity
$\phi((ba^i)(ba^{i+1})) = (ba^{ik})(ba^{(i+1)k}) = \theta(ba^i)\theta(ba^{i+1})$
on reflection-cycle edges under `typeOneTypeTwoIso`. -/
theorem typeOneTypeTwoIso_mapEdge_sr_add {n k r : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n)
    (hcop : Nat.Coprime k n) (i : ZMod n) :
    Sym2.map (typeOneTypeTwoIso (r := r) hk hkn hcop)
        s(DihedralGroup.sr i, DihedralGroup.sr (i + 1)) =
      s(DihedralGroup.sr (i * (k : ZMod n)), DihedralGroup.sr ((i + 1) * (k : ZMod n))) := rfl

/-- Edge-mapping identity
$\phi(a^i (ba^{r-i})) = a^{ik} (ba^{(r-i)k}) = \theta(a^i)\theta(ba^{r-i})$ on cross-edges under
`typeOneTypeTwoIso`. -/
theorem typeOneTypeTwoIso_mapEdge_r_sr {n k r : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n)
    (hcop : Nat.Coprime k n) (i : ZMod n) :
    Sym2.map (typeOneTypeTwoIso (r := r) hk hkn hcop)
        s(DihedralGroup.r i, DihedralGroup.sr ((r : ZMod n) - i)) =
      s(DihedralGroup.r (i * (k : ZMod n)),
        DihedralGroup.sr (((r : ZMod n) - i) * (k : ZMod n))) := rfl

/-- Existence of `r < n` solving `t ≡ k * r (mod n)` whenever `1 ≤ n` and `Nat.Coprime k n`. -/
theorem exists_mul_mod_eq {n k t : ℕ} (hn : 1 ≤ n) (hcop : Nat.Coprime k n) :
    ∃ r : ℕ, r < n ∧ (t : ZMod n) = ((k * r : ℕ) : ZMod n) := by
  have _ : NeZero n := ⟨by omega⟩
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime k hcop
  let z : ZMod n := (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * (t : ZMod n))
  refine ⟨z.val, z.val_lt, ?_⟩
  rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  dsimp only [z]
  rw [← mul_assoc, ← ZMod.coe_unitOfCoprime k hcop, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, one_mul]

/-- Every type-two cubic dihedral Cayley graph $\mathrm{Cay}(D_n; \{a^k, a^{n-k}, ba^t\})$
(with $1 \le k < n / 2$ and $\gcd(k, n) = 1$) is isomorphic to some type-one graph
$\mathrm{Cay}(D_n; \{a, a^{n-1}, ba^r\})$ with $r < n$. -/
theorem exists_typeOneTypeTwoIso {n k t : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n)
    (hcop : Nat.Coprime k n) :
    ∃ r : ℕ, r < n ∧
      Nonempty (mulCayley (typeOneGenSet n r) ≃g mulCayley (typeTwoGenSet n k t)) := by
  obtain ⟨r, hr, hmod⟩ := exists_mul_mod_eq (t := t) (by omega) hcop
  refine ⟨r, hr, ⟨?_⟩⟩
  rw [typeTwoGenSet_congr_t hmod]
  exact typeOneTypeTwoIso hk hkn hcop

/-- For $1 \le k < n / 2$, $\gcd(k, n) = 1$, and $t \in \mathbb{N}$ (in particular
$0 \le t \le n - 1$), the cubic Cayley graph $\mathrm{Cay}(D_n; S_2)$ with
$S_2 = \{a^k, a^{n-k}, ba^t\}$ is highly distance-balanced. -/
theorem cayleyTypeTwo_isHighlyDistanceBalanced {n k t : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n)
    (hcop : Nat.Coprime k n) :
    (mulCayley (typeTwoGenSet n k t)).IsHighlyDistanceBalanced := by
  obtain ⟨r, _, ⟨φ⟩⟩ := exists_typeOneTypeTwoIso (t := t) hk hkn hcop
  exact φ.isHighlyDistanceBalanced_iff.mpr (cayleyTypeOne_isHighlyDistanceBalanced (by omega))

end TheoremTwo

/-! ### 3. Concrete Instantiations (Figure 1 and Section 3) -/

section Instantiations

/-- The cubic Cayley graph $\mathrm{Cay}(D_6; \{a, a^5, ba^2\})$ is highly distance-balanced. -/
theorem isHighlyDistanceBalanced_fig1D6Graph : fig1D6Graph.IsHighlyDistanceBalanced :=
  cayleyTypeOne_isHighlyDistanceBalanced (n := 6) (r := 2) (by decide)

/-- The cubic Cayley graph $\mathrm{Cay}(D_7; \{a^3, a^4, ba^5\})$ is highly distance-balanced. -/
theorem isHighlyDistanceBalanced_fig1D7Graph : fig1D7Graph.IsHighlyDistanceBalanced :=
  cayleyTypeTwo_isHighlyDistanceBalanced (n := 7) (k := 3) (t := 5) (by decide) (by decide)
    (by decide)

/-- The $5$-regular Cayley graph $\mathrm{Cay}(D_9; \{a^3, a^6, b, ba^2, ba^3\})$ is not highly
distance-balanced. -/
theorem not_isHighlyDistanceBalanced_sec3D9 :
    ¬ (mulCayley sec3D9GenSet).IsHighlyDistanceBalanced := by
  have hed : (2 : ℕ∞) ≤ (mulCayley sec3D9GenSet).ediam := by
    rw [← natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp connected_sec3D9),
      diam_sec3D9]
    decide
  exact not_isHighlyDistanceBalanced_of_not_isLDistanceBalanced (by decide) hed
    not_isLDistanceBalanced_two_sec3D9

/-- The cubic Cayley graph $\mathrm{Cay}(A_4; \{(1\;2\;3), (1\;3\;2), (1\;2)(3\;4)\})$ is not
highly distance-balanced. -/
theorem not_isHighlyDistanceBalanced_sec3A4 :
    ¬ (mulCayley sec3A4GenSet).IsHighlyDistanceBalanced := by
  have hed : (2 : ℕ∞) ≤ (mulCayley sec3A4GenSet).ediam := by
    rw [← natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp connected_sec3A4),
      diam_sec3A4]
    decide
  exact not_isHighlyDistanceBalanced_of_not_isLDistanceBalanced (by decide) hed
    not_isLDistanceBalanced_two_sec3A4

/-- The cubic Cayley graph $\mathrm{Cay}(S_4; \{(1\;2), (2\;4), (1\;2)(3\;4)\})$ is not highly
distance-balanced. -/
theorem not_isHighlyDistanceBalanced_sec3S4 :
    ¬ (mulCayley sec3S4GenSet).IsHighlyDistanceBalanced := by
  have hed : (3 : ℕ∞) ≤ (mulCayley sec3S4GenSet).ediam := by
    rw [← natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp connected_sec3S4),
      diam_sec3S4]
    decide
  exact not_isHighlyDistanceBalanced_of_not_isLDistanceBalanced (by decide) hed
    not_isLDistanceBalanced_three_sec3S4

end Instantiations

end Papers.arxiv_2412_18893

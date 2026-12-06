module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steve Butler, Kimberly Hadaway,
   Victoria Lenius, Preston Martens, and Marshall Moats, "Lucky cars and lucky spots in parking
   functions", arXiv:2412.07873 (v1), https://arxiv.org/abs/2412.07873. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.ParkingFunction.Basic
public import Papers.arxiv_2412_07873.LatticePaths

/-!
# Dyck Path Bijections for Weakly-Increasing and Weakly-Decreasing Parking Functions

Formalization of the geometric bijections between size-`n` Dyck paths and weakly-increasing
and weakly-decreasing parking functions, Catalan enumeration, and Figure 2 (`n = 8`) benchmarks
from Steve Butler, Kimberly Hadaway, Victoria Lenius, Preston Martens, and Marshall Moats,
*Lucky cars and lucky spots in parking functions* (`lucky.tex`,
`arXiv:2412.07873v1`, Section 4).

## Main declarations

- `Papers.arxiv_2412_07873.weaklyIncParkingFunctions`,
  `Papers.arxiv_2412_07873.weaklyDecParkingFunctions`,
  `Papers.arxiv_2412_07873.mem_weaklyIncParkingFunctions_iff`,
  `Papers.arxiv_2412_07873.mem_weaklyDecParkingFunctions_iff`,
  `Papers.arxiv_2412_07873.weaklyIncEquivWeaklyDec`.
- `Papers.arxiv_2412_07873.transposePath`,
  `Papers.arxiv_2412_07873.northAbscissa`,
  `Papers.arxiv_2412_07873.dyckEquivWeaklyIncPF`,
  `Papers.arxiv_2412_07873.dyckEquivWeaklyDecPF`,
  `Papers.arxiv_2412_07873.card_weaklyIncParkingFunctions`,
  `Papers.arxiv_2412_07873.card_weaklyDecParkingFunctions`.
- `Papers.arxiv_2412_07873.fig2DyckPath`,
  `Papers.arxiv_2412_07873.dyckEquivWeaklyIncPF_fig2DyckPath`,
  `Papers.arxiv_2412_07873.dyckEquivWeaklyDecPF_fig2DyckPath`.

## Source correspondence

Anchored to `lucky.tex` (`arXiv:2412.07873v1`, Section 4, lines 360–420):
- Geometric bijections to weakly-increasing and weakly-decreasing parking functions and
  Figure 2 (`lucky.tex:371-420`): `weaklyIncParkingFunctions`, `weaklyDecParkingFunctions`,
  `weaklyIncEquivWeaklyDec`, `northAbscissa`, `dyckEquivWeaklyIncPF`, `dyckEquivWeaklyDecPF`,
  `card_weaklyIncParkingFunctions`, `card_weaklyDecParkingFunctions`, `fig2DyckPath`,
  `dyckEquivWeaklyIncPF_fig2DyckPath`, `dyckEquivWeaklyDecPF_fig2DyckPath`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_07873

open Combinatorics PaperLib.CylindricPartition

section ListNotHelpers

private theorem count_false_map_not (s : List Bool) :
    (s.map Bool.not).count false = s.count true := by
  induction s with
  | nil => simp
  | cons b s ih => cases b <;> simp [ih]

private theorem count_true_map_not (s : List Bool) :
    (s.map Bool.not).count true = s.count false := by
  induction s with
  | nil => simp
  | cons b s ih => cases b <;> simp [ih]

end ListNotHelpers

/-! ### 3. Weakly-Increasing and Weakly-Decreasing Parking Functions -/

/-- The finset of weakly-increasing parking functions of length `n`. -/
@[nolint defsWithUnderscore]
def weaklyIncParkingFunctions (n : ℕ) : Finset (Fin n → Fin n) :=
  (parkingFunctions n).filter Monotone

/-- Definitional unfolding of `Papers.arxiv_2412_07873.weaklyIncParkingFunctions`. -/
theorem weaklyIncParkingFunctions_def (n : ℕ) :
    weaklyIncParkingFunctions n = (parkingFunctions n).filter Monotone := by rfl

/-- Membership characterization for `Papers.arxiv_2412_07873.weaklyIncParkingFunctions`. -/
@[simp, grind =]
theorem mem_weaklyIncParkingFunctions {n : ℕ} {x : Fin n → Fin n} :
    x ∈ weaklyIncParkingFunctions n ↔ IsParkingFunction x ∧ Monotone x := by
  simp [weaklyIncParkingFunctions_def]

/-- The finset of weakly-decreasing parking functions of length `n`. -/
@[nolint defsWithUnderscore]
def weaklyDecParkingFunctions (n : ℕ) : Finset (Fin n → Fin n) :=
  (parkingFunctions n).filter Antitone

/-- Definitional unfolding of `Papers.arxiv_2412_07873.weaklyDecParkingFunctions`. -/
theorem weaklyDecParkingFunctions_def (n : ℕ) :
    weaklyDecParkingFunctions n = (parkingFunctions n).filter Antitone := by rfl

/-- Membership characterization for `Papers.arxiv_2412_07873.weaklyDecParkingFunctions`. -/
@[simp, grind =]
theorem mem_weaklyDecParkingFunctions {n : ℕ} {x : Fin n → Fin n} :
    x ∈ weaklyDecParkingFunctions n ↔ IsParkingFunction x ∧ Antitone x := by
  simp [weaklyDecParkingFunctions_def]

private theorem card_filter_lt_fin {n : ℕ} (j : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ i < j).card = j.1 := by
  rw [← Finset.card_range j.1]
  refine Finset.card_bij (fun i _ ↦ i.1)
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans j.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)

/-- A weakly-increasing preference vector `x : Fin n → Fin n` is a parking function if and only
if `x i ≤ i` for all `i : Fin n`. -/
theorem mem_weaklyIncParkingFunctions_iff {n : ℕ} {x : Fin n → Fin n} :
    x ∈ weaklyIncParkingFunctions n ↔ Monotone x ∧ ∀ i : Fin n, x i ≤ i := by
  rw [mem_weaklyIncParkingFunctions]
  constructor
  · rintro ⟨hxpf, hxmono⟩
    refine ⟨hxmono, fun i ↦ ?_⟩
    by_contra hnot
    have hlt : i < x i := lt_of_not_ge hnot
    have hsub : (Finset.univ.filter fun k : Fin n ↦ x k ≤ i) ⊆
        Finset.univ.filter fun k : Fin n ↦ k < i := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hkge
      exact not_lt_of_ge ((hxmono (le_of_not_gt hkge)).trans hk) hlt
    have hcard := ((isParkingFunction_iff.mp hxpf) i).trans (Finset.card_le_card hsub)
    rw [card_filter_lt_fin] at hcard; omega
  · rintro ⟨hxmono, hle⟩
    exact ⟨(isParkingFunction_iff_exists_perm_le x).mpr ⟨Equiv.refl _, hle⟩, hxmono⟩

private theorem antitone_iff_monotone_comp_rev {n : ℕ} (x : Fin n → Fin n) :
    Antitone x ↔ Monotone (fun i : Fin n ↦ x i.rev) :=
  ⟨fun h _ _ hab ↦ h (Fin.rev_le_rev.mpr hab), fun h a b hab ↦ by
    simpa [Fin.rev_rev] using h (Fin.rev_le_rev.mpr hab)⟩

/-- A weakly-decreasing preference vector `x : Fin n → Fin n` is a parking function if and only
if `x i ≤ i.rev` for all `i : Fin n`. -/
theorem mem_weaklyDecParkingFunctions_iff {n : ℕ} {x : Fin n → Fin n} :
    x ∈ weaklyDecParkingFunctions n ↔ Antitone x ∧ ∀ i : Fin n, x i ≤ i.rev := by
  rw [mem_weaklyDecParkingFunctions, antitone_iff_monotone_comp_rev,
    ← isParkingFunction_comp_equiv x Fin.revPerm]
  have hcomp : (x ∘ Fin.revPerm) = fun i : Fin n ↦ x i.rev := rfl
  rw [hcomp]
  have hiff : IsParkingFunction (fun i : Fin n ↦ x i.rev) ∧ Monotone (fun i : Fin n ↦ x i.rev) ↔
      Monotone (fun i : Fin n ↦ x i.rev) ∧ ∀ i : Fin n, x i.rev ≤ i := by
    simpa [mem_weaklyIncParkingFunctions] using
      (mem_weaklyIncParkingFunctions_iff (x := fun i : Fin n ↦ x i.rev))
  rw [hiff]
  refine and_congr_right fun _ ↦
    ⟨fun h (i : Fin n) ↦ by simpa [Fin.rev_rev] using h i.rev,
      fun h (i : Fin n) ↦ by simpa [Fin.rev_rev] using h i.rev⟩

/-- Reversal equivalence `x ↦ x ∘ Fin.revPerm` between weakly-increasing and weakly-decreasing
parking functions of length `n`. -/
@[nolint defsWithUnderscore]
def weaklyIncEquivWeaklyDec (n : ℕ) :
    {x : Fin n → Fin n // x ∈ weaklyIncParkingFunctions n} ≃
      {x : Fin n → Fin n // x ∈ weaklyDecParkingFunctions n} where
  toFun x := ⟨fun i ↦ x.1 i.rev, by
    have hx := mem_weaklyIncParkingFunctions_iff.mp x.2
    exact mem_weaklyDecParkingFunctions_iff.mpr
      ⟨(antitone_iff_monotone_comp_rev (fun i ↦ x.1 i.rev)).mpr (by simpa [Fin.rev_rev] using hx.1),
        fun i ↦ by simpa [Fin.rev_rev] using hx.2 i.rev⟩⟩
  invFun x := ⟨fun i ↦ x.1 i.rev, by
    have hx := mem_weaklyDecParkingFunctions_iff.mp x.2
    refine mem_weaklyIncParkingFunctions_iff.mpr
      ⟨(antitone_iff_monotone_comp_rev x.1).mp hx.1, fun i ↦ ?_⟩
    simpa [Fin.rev_rev] using hx.2 i.rev⟩
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

@[simp, grind =]
theorem weaklyIncEquivWeaklyDec_apply (n : ℕ)
    (x : {x : Fin n → Fin n // x ∈ weaklyIncParkingFunctions n}) (i : Fin n) :
    (weaklyIncEquivWeaklyDec n x).1 i = x.1 i.rev := by rfl

@[simp, grind =]
theorem weaklyIncEquivWeaklyDec_symm_apply (n : ℕ)
    (x : {x : Fin n → Fin n // x ∈ weaklyDecParkingFunctions n}) (i : Fin n) :
    ((weaklyIncEquivWeaklyDec n).symm x).1 i = x.1 i.rev := by rfl

/-! ### 4. Transpose Symmetry and Row-to-Column Bijections -/

/-- Transpose involution on East--North lattice paths from `(0, 0)` to `(k, ℓ)`, swapping East
(`false`) and North (`true`) steps. -/
@[nolint defsWithUnderscore]
def transposePath {k ℓ : ℕ} : LatticePath (0, 0) (k, ℓ) ≃ LatticePath (0, 0) (ℓ, k) where
  toFun P := ⟨P.steps.map Bool.not, by
    rw [endPoint_origin, count_false_map_not, count_true_map_not]
    have hcf := P.count_false; have hct := P.count_true; ext <;> dsimp only <;> omega⟩
  invFun Q := ⟨Q.steps.map Bool.not, by
    rw [endPoint_origin, count_false_map_not, count_true_map_not]
    have hcf := Q.count_false; have hct := Q.count_true; ext <;> dsimp only <;> omega⟩
  left_inv P := by
    apply LatticePath.ext; dsimp only
    rw [List.map_map, show Bool.not ∘ Bool.not = id from funext Bool.not_not, List.map_id]
  right_inv Q := by
    apply LatticePath.ext; dsimp only
    rw [List.map_map, show Bool.not ∘ Bool.not = id from funext Bool.not_not, List.map_id]

@[simp, grind =]
theorem transposePath_steps {k ℓ : ℕ} (P : LatticePath (0, 0) (k, ℓ)) :
    (transposePath P).steps = P.steps.map Bool.not := by rfl

@[simp, grind =]
theorem transposePath_symm {k ℓ : ℕ} :
    (transposePath (k := k) (ℓ := ℓ)).symm = transposePath := by rfl

private theorem getElem?_eastHeights_map_not (y₀ : ℤ) (s : List Bool) (i : ℕ)
    (hi : i < s.count true) :
    ∃ c : ℕ,
      (eastHeights y₀ (s.map Bool.not))[i]? = some (y₀ + (c : ℤ)) ∧
        i + c < s.length ∧ s[i + c]? = some true ∧
        (s.take (i + c)).count false = c ∧ (s.take (i + c)).count true = i := by
  induction s generalizing y₀ i with
  | nil => simp at hi
  | cons b s ih =>
    cases b
    · have hi' : i < s.count true := by simpa using hi
      obtain ⟨c, hval, hlen, hget, hcf, hct⟩ := ih (y₀ + 1) i hi'
      refine ⟨c + 1, ?_, by simp; omega, ?_, ?_, ?_⟩
      · simpa only [List.map_cons, Bool.not_false, eastHeights_cons_true,
          show y₀ + 1 + (c : ℤ) = y₀ + ((c + 1 : ℕ) : ℤ) by omega] using hval
      · simpa [show i + (c + 1) = (i + c) + 1 by omega] using hget
      · simp [show i + (c + 1) = (i + c) + 1 by omega, hcf]
      · simp [show i + (c + 1) = (i + c) + 1 by omega, hct]
    · cases i with
      | zero => exact ⟨0, by simp, by simp, by simp, by simp, by simp⟩
      | succ i' =>
        have hi' : i' < s.count true := by simpa using hi
        obtain ⟨c, hval, hlen, hget, hcf, hct⟩ := ih y₀ i' hi'
        refine ⟨c, ?_, by simp; omega, ?_, ?_, ?_⟩
        · simpa only [List.map_cons, Bool.not_true, eastHeights_cons_false,
            List.getElem?_cons_succ] using hval
        · simpa [show i' + 1 + c = (i' + c) + 1 by omega] using hget
        · simp [show i' + 1 + c = (i' + c) + 1 by omega, hcf]
        · simp [show i' + 1 + c = (i' + c) + 1 by omega, hct]

private theorem eastHeight_transpose_eq {n : ℕ} (P : LatticePath (0, 0) (n, n)) (i : Fin n) :
    ∃ c : ℕ, (transposePath P).eastHeight i = (c : ℤ) ∧
      i.1 + c < P.steps.length ∧ P.steps[i.1 + c]? = some true ∧
      (P.steps.take (i.1 + c)).count false = c ∧ (P.steps.take (i.1 + c)).count true = i.1 := by
  have hct : P.steps.count true = n := by have := P.count_true; omega
  obtain ⟨c, hval, hlen, hget, htakef, htaket⟩ :=
    getElem?_eastHeights_map_not 0 P.steps i.1 (by rw [hct]; exact i.2)
  refine ⟨c, ?_, hlen, hget, htakef, htaket⟩
  have hlt : i.1 < (eastHeights (0, 0).2 (transposePath P).steps).length := by
    rw [eastHeights_length, transposePath_steps, count_false_map_not, hct]; exact i.2
  have hmem : (eastHeights (0, 0).2 (transposePath P).steps)[i.1]? =
      some ((transposePath P).eastHeight i) := by
    rw [LatticePath.eastHeight_def]; exact List.getElem?_eq_getElem hlt
  rw [transposePath_steps] at hmem
  change (eastHeights 0 (P.steps.map Bool.not))[i.1]? =
    some ((transposePath P).eastHeight i) at hmem
  rw [hval] at hmem
  have heq := (Option.some.inj hmem).symm
  simpa using heq

private theorem isAboveDiag_iff_eastHeight_transpose_le {n : ℕ} (P : LatticePath (0, 0) (n, n)) :
    IsAboveDiag P ↔ ∀ i : Fin n, (transposePath P).eastHeight i ≤ (i.1 : ℤ) := by
  have hct : P.steps.count true = n := by have := P.count_true; omega
  have hcf : P.steps.count false = n := by have := P.count_false; omega
  constructor
  · intro hP i
    obtain ⟨c, heh, hlen, _, htakef, htaket⟩ := eastHeight_transpose_eq P i
    have hv : P.vertex (i.1 + c) = ((c : ℤ), (i.1 : ℤ)) := by rw [vertex_origin, htakef, htaket]
    have hle := hP (i.1 + c) (le_of_lt hlen)
    rw [hv] at hle; rwa [heh]
  · intro hle m _
    rw [vertex_origin]
    set a := (P.steps.take m).count false
    set b := (P.steps.take m).count true
    have hb_le : b ≤ n := by rw [← hct]; exact (List.take_sublist m P.steps).count_le true
    rcases eq_or_lt_of_le hb_le with hb_eq | hb_lt
    · have ha_le : a ≤ n := by rw [← hcf]; exact (List.take_sublist m P.steps).count_le false
      exact Int.ofNat_le.mpr (by omega)
    · obtain ⟨c, heh, hlen, hget, htakef, htaket⟩ := eastHeight_transpose_eq P ⟨b, hb_lt⟩
      dsimp only at htakef htaket
      have hci : c ≤ b := by
        have h := hle ⟨b, hb_lt⟩; rw [heh] at h; exact Int.ofNat_le.mp h
      have hm_le : m ≤ b + c := by
        by_contra hgt
        have hvsnd : (P.vertex (b + c + 1)).2 ≤ (P.vertex m).2 := P.vertex_mono_snd (by omega)
        have hstep : P.steps.take (b + c + 1) = P.steps.take (b + c) ++ [true] := by
          rw [List.take_succ_eq_append_getElem hlen]
          rw [List.getElem?_eq_getElem hlen] at hget; rw [Option.some.inj hget]
        have hv1 : (P.vertex (b + c + 1)).2 = (b + 1 : ℤ) := by
          rw [vertex_origin, hstep, List.count_append, List.count_append, htaket]; simp
        have hv2 : (P.vertex m).2 = (b : ℤ) := by rw [vertex_origin]
        omega
      have hvfst : (P.vertex m).1 ≤ (P.vertex (b + c)).1 := P.vertex_mono_fst hm_le
      have hv_m : (P.vertex m).1 = (a : ℤ) := by rw [vertex_origin]
      have hv_bc : (P.vertex (b + c)).1 = (c : ℤ) := by rw [vertex_origin, htakef]
      rw [hv_m, hv_bc] at hvfst
      exact Int.ofNat_le.mpr ((Int.ofNat_le.mp hvfst).trans hci)

/-- For a size-`n` Dyck path `P` and row `i : Fin n` (spanning `[i, i + 1]`), `northAbscissa P i`
is the `x`-coordinate of the unique North step `(x_i, i) → (x_i, i + 1)` of `P`. -/
@[nolint defsWithUnderscore]
def northAbscissa {n : ℕ} (P : NorthEastDyckPath n) (i : Fin n) : Fin n :=
  ⟨((transposePath P.1).eastHeight i).toNat, by
    have hle := (isAboveDiag_iff_eastHeight_transpose_le P.1).mp P.2 i
    have hlo := ((transposePath P.1).eastHeight_bounds i).1
    dsimp only at hlo; omega⟩

/-- Definitional unfolding of `Papers.arxiv_2412_07873.northAbscissa`. -/
theorem northAbscissa_def {n : ℕ} (P : NorthEastDyckPath n) (i : Fin n) :
    (northAbscissa P i : ℕ) = ((transposePath P.1).eastHeight i).toNat := by rfl

/-- The row-wise North-step abscissa sequence `northAbscissa P` is weakly increasing. -/
theorem northAbscissa_mono {n : ℕ} (P : NorthEastDyckPath n) : Monotone (northAbscissa P) := by
  intro a b hab
  have hmono := (transposePath P.1).eastHeight_mono hab
  change ((transposePath P.1).eastHeight a).toNat ≤ ((transposePath P.1).eastHeight b).toNat
  omega

/-- Every row `i : Fin n` of a Dyck path `P` satisfies `northAbscissa P i ≤ i`. -/
theorem northAbscissa_le {n : ℕ} (P : NorthEastDyckPath n) (i : Fin n) :
    northAbscissa P i ≤ i := by
  have hle := (isAboveDiag_iff_eastHeight_transpose_le P.1).mp P.2 i
  change ((transposePath P.1).eastHeight i).toNat ≤ i.1
  omega

private theorem northAbscissa_spec_aux {n : ℕ} (P : NorthEastDyckPath n) (i : Fin n) :
    let c := (northAbscissa P i).1
    i.1 + c < P.1.steps.length ∧ P.1.steps[i.1 + c]? = some true ∧
      P.1.vertex (i.1 + c) = ((c : ℤ), (i.1 : ℤ)) ∧
      P.1.vertex (i.1 + c + 1) = ((c : ℤ), (i.1 : ℤ) + 1) := by
  obtain ⟨c', heh, hlen, hget, htakef, htaket⟩ := eastHeight_transpose_eq P.1 i
  have hc : (northAbscissa P i).1 = c' := by rw [northAbscissa_def, heh]; omega
  rw [hc]
  have htake : P.1.steps.take (i.1 + c' + 1) = P.1.steps.take (i.1 + c') ++ [true] := by
    rw [List.take_succ_eq_append_getElem hlen]
    rw [List.getElem?_eq_getElem hlen] at hget; rw [Option.some.inj hget]
  refine ⟨hlen, hget, ?_, ?_⟩
  · rw [vertex_origin, htakef, htaket]
  · rw [vertex_origin, htake, List.count_append, List.count_append, htakef, htaket]; simp

/-- At row `i`, `P.1` visits `(northAbscissa P i, i)` at step index `i + northAbscissa P i`. -/
theorem northAbscissa_vertex {n : ℕ} (P : NorthEastDyckPath n) (i : Fin n) :
    P.1.vertex (i.1 + (northAbscissa P i).1) = (((northAbscissa P i).1 : ℤ), (i.1 : ℤ)) :=
  (northAbscissa_spec_aux P i).2.2.1

/-- At row `i`, `P.1` visits `(northAbscissa P i, i + 1)` at step index
`i + northAbscissa P i + 1`. -/
theorem northAbscissa_vertex_succ {n : ℕ} (P : NorthEastDyckPath n) (i : Fin n) :
    P.1.vertex (i.1 + (northAbscissa P i).1 + 1) =
      (((northAbscissa P i).1 : ℤ), (i.1 : ℤ) + 1) :=
  (northAbscissa_spec_aux P i).2.2.2

/-- The step of `P.1` starting at `(northAbscissa P i, i)` is a North step (`true`). -/
theorem northAbscissa_step {n : ℕ} (P : NorthEastDyckPath n) (i : Fin n) :
    P.1.steps[i.1 + (northAbscissa P i).1]? = some true :=
  (northAbscissa_spec_aux P i).2.1

/-- Exact vertex characterization of `northAbscissa P i`: `c = (northAbscissa P i).1` if and only
if `P.1` traverses `(c, i) → (c, i + 1)` at step index `i + c`. -/
theorem eq_northAbscissa_iff {n : ℕ} (P : NorthEastDyckPath n) (i : Fin n) (c : ℕ) :
    c = (northAbscissa P i).1 ↔
      P.1.vertex (i.1 + c) = ((c : ℤ), (i.1 : ℤ)) ∧
      P.1.vertex (i.1 + c + 1) = ((c : ℤ), (i.1 : ℤ) + 1) := by
  constructor
  · rintro rfl; exact ⟨northAbscissa_vertex P i, northAbscissa_vertex_succ P i⟩
  · rintro ⟨hv1, hv2⟩
    set c₀ := (northAbscissa P i).1
    have h1 := northAbscissa_vertex P i; have h2 := northAbscissa_vertex_succ P i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := P.1.vertex_mono_snd (show i.1 + c + 1 ≤ i.1 + c₀ by omega)
      rw [hv2, h1] at hm; dsimp only at hm; omega
    · have hm := P.1.vertex_mono_snd (show i.1 + c₀ + 1 ≤ i.1 + c by omega)
      rw [h2, hv1] at hm; dsimp only at hm; omega

/-- Equivalent step characterization of `northAbscissa P i`. -/
theorem eq_northAbscissa_iff_step {n : ℕ} (P : NorthEastDyckPath n) (i : Fin n) (c : ℕ) :
    c = (northAbscissa P i).1 ↔
      P.1.steps[i.1 + c]? = some true ∧ P.1.vertex (i.1 + c) = ((c : ℤ), (i.1 : ℤ)) := by
  rw [eq_northAbscissa_iff]
  constructor
  · rintro ⟨hv1, hv2⟩
    exact ⟨(getElem_of_vertex_succ_true P.1 (by rw [hv1, hv2]) (by rw [hv1, hv2])).2, hv1⟩
  · rintro ⟨hstep, hv1⟩
    have hm : i.1 + c < P.1.steps.length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hstep; cases hstep
    have hs := P.1.vertex_succ hm
    have htrue : P.1.steps[i.1 + c]'hm = true := by
      rw [List.getElem?_eq_getElem hm] at hstep; exact Option.some.inj hstep
    rw [htrue, stepDelta_true, hv1] at hs
    exact ⟨hv1, by simpa using hs⟩

/-- Existence and uniqueness of the North-step column `c < n` in row `i` of `P`. -/
theorem existsUnique_northAbscissa {n : ℕ} (P : NorthEastDyckPath n) (i : Fin n) :
    ∃! c : ℕ, c < n ∧ P.1.vertex (i.1 + c) = ((c : ℤ), (i.1 : ℤ)) ∧
      P.1.vertex (i.1 + c + 1) = ((c : ℤ), (i.1 : ℤ) + 1) :=
  ⟨(northAbscissa P i).1,
    ⟨(northAbscissa P i).2, northAbscissa_vertex P i, northAbscissa_vertex_succ P i⟩,
    fun c ⟨_, hv1, hv2⟩ ↦ (eq_northAbscissa_iff P i c).mpr ⟨hv1, hv2⟩⟩

private def eastHeightsOfPF {n : ℕ} (x : {x : Fin n → Fin n // x ∈ weaklyIncParkingFunctions n}) :
    {h : Fin n → ℤ // Monotone h ∧ ∀ t : Fin n, (0 : ℤ) ≤ h t ∧ h t ≤ (n : ℤ)} :=
  let hx := mem_weaklyIncParkingFunctions_iff.mp x.2
  ⟨fun i ↦ (x.1 i : ℤ), fun _ _ hab ↦ Int.ofNat_le.mpr (hx.1 hab),
    fun i ↦ ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (le_of_lt (x.1 i).2)⟩⟩

private theorem eastHeight_symm_eastHeightsOfPF {n : ℕ}
    (x : {x : Fin n → Fin n // x ∈ weaklyIncParkingFunctions n}) (i : Fin n) :
    ((LatticePath.equivMonotone (A := (0, 0)) (E := ((n : ℤ), (n : ℤ)))
      (by positivity) (by positivity)).symm (eastHeightsOfPF x)).eastHeight i = (x.1 i : ℤ) := by
  let e := LatticePath.equivMonotone (A := (0, 0)) (E := ((n : ℤ), (n : ℤ)))
    (by positivity) (by positivity)
  have happly := congrArg (fun f ↦ f.1 i) (e.apply_symm_apply (eastHeightsOfPF x))
  rw [LatticePath.equivMonotone_apply] at happly
  exact happly

/-- Geometric bijection between size-`n` Dyck paths and weakly-increasing parking functions of
length `n`. -/
@[nolint defsWithUnderscore]
def dyckEquivWeaklyIncPF (n : ℕ) :
    NorthEastDyckPath n ≃ {x : Fin n → Fin n // x ∈ weaklyIncParkingFunctions n} where
  toFun P := ⟨northAbscissa P, mem_weaklyIncParkingFunctions_iff.mpr
    ⟨northAbscissa_mono P, northAbscissa_le P⟩⟩
  invFun x :=
    let Q := (LatticePath.equivMonotone (A := (0, 0)) (E := ((n : ℤ), (n : ℤ)))
      (by positivity) (by positivity)).symm (eastHeightsOfPF x)
    ⟨transposePath.symm Q, by
      rw [isAboveDiag_iff_eastHeight_transpose_le]
      intro i
      rw [transposePath.apply_symm_apply, eastHeight_symm_eastHeightsOfPF x i]
      exact Int.ofNat_le.mpr ((mem_weaklyIncParkingFunctions_iff.mp x.2).2 i)⟩
  left_inv P := by
    apply Subtype.ext; dsimp only
    let e := LatticePath.equivMonotone (A := (0, 0)) (E := ((n : ℤ), (n : ℤ)))
      (by positivity) (by positivity)
    have hfun : eastHeightsOfPF ⟨northAbscissa P, mem_weaklyIncParkingFunctions_iff.mpr
        ⟨northAbscissa_mono P, northAbscissa_le P⟩⟩ = e (transposePath P.1) := by
      apply Subtype.ext; funext i; dsimp only [eastHeightsOfPF]
      rw [LatticePath.equivMonotone_apply, northAbscissa_def]
      have hlo := ((transposePath P.1).eastHeight_bounds i).1
      dsimp only at hlo; omega
    change transposePath.symm (e.symm _) = P.1
    rw [hfun, e.symm_apply_apply, transposePath.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext; funext i; apply Fin.ext
    dsimp only [northAbscissa_def]
    let Q := (LatticePath.equivMonotone (A := (0, 0)) (E := ((n : ℤ), (n : ℤ)))
      (by positivity) (by positivity)).symm (eastHeightsOfPF x)
    change ((transposePath (transposePath.symm Q)).eastHeight i).toNat = (x.1 i).1
    rw [transposePath.apply_symm_apply, eastHeight_symm_eastHeightsOfPF x i]
    simp

@[simp, grind =]
theorem dyckEquivWeaklyIncPF_apply {n : ℕ} (P : NorthEastDyckPath n) (i : Fin n) :
    (dyckEquivWeaklyIncPF n P).1 i = northAbscissa P i := by rfl

@[simp, grind =]
theorem northAbscissa_dyckEquivWeaklyIncPF_symm {n : ℕ}
    (x : {x : Fin n → Fin n // x ∈ weaklyIncParkingFunctions n}) (i : Fin n) :
    northAbscissa ((dyckEquivWeaklyIncPF n).symm x) i = x.1 i :=
  congrArg (fun y ↦ y.1 i) ((dyckEquivWeaklyIncPF n).apply_symm_apply x)

/-- Geometric bijection between size-`n` Dyck paths and weakly-decreasing parking functions of
length `n`. -/
@[nolint defsWithUnderscore]
def dyckEquivWeaklyDecPF (n : ℕ) :
    NorthEastDyckPath n ≃ {x : Fin n → Fin n // x ∈ weaklyDecParkingFunctions n} :=
  (dyckEquivWeaklyIncPF n).trans (weaklyIncEquivWeaklyDec n)

@[simp, grind =]
theorem dyckEquivWeaklyDecPF_apply {n : ℕ} (P : NorthEastDyckPath n) (i : Fin n) :
    (dyckEquivWeaklyDecPF n P).1 i = northAbscissa P i.rev := by rfl

@[simp, grind =]
theorem northAbscissa_dyckEquivWeaklyDecPF_symm {n : ℕ}
    (x : {x : Fin n → Fin n // x ∈ weaklyDecParkingFunctions n}) (i : Fin n) :
    northAbscissa ((dyckEquivWeaklyDecPF n).symm x) i = x.1 i.rev := by
  have h := congrArg (fun y ↦ y.1 i.rev) ((dyckEquivWeaklyDecPF n).apply_symm_apply x)
  rw [dyckEquivWeaklyDecPF_apply, Fin.rev_rev] at h
  exact h

/-- The number of weakly-increasing parking functions of length `n` is `catalan n`. -/
theorem card_weaklyIncParkingFunctions (n : ℕ) :
    (weaklyIncParkingFunctions n).card = catalan n := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (dyckEquivWeaklyIncPF n), card_northEastDyckPath]

/-- The number of weakly-decreasing parking functions of length `n` is `catalan n`. -/
theorem card_weaklyDecParkingFunctions (n : ℕ) :
    (weaklyDecParkingFunctions n).card = catalan n := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (dyckEquivWeaklyDecPF n), card_northEastDyckPath]

/-! ### 5. Figure 2 (`n = 8`) Benchmark Checks -/

/-- Concrete benchmark Dyck path of size `8` with step word `NNENNNEEEENENNEE`. -/
@[nolint defsWithUnderscore]
def fig2DyckPath : NorthEastDyckPath 8 :=
  ⟨⟨[true, true, false, true, true, true, false, false,
      false, false, true, false, true, true, false, false], by decide⟩, by decide⟩

/-- Weakly-increasing parking function benchmark on `fig2DyckPath`:
`dyckEquivWeaklyIncPF 8 fig2DyckPath` equals `![0, 0, 1, 1, 1, 5, 6, 6]`
(1-indexed `(1, 1, 2, 2, 2, 6, 7, 7)`). -/
theorem dyckEquivWeaklyIncPF_fig2DyckPath :
    (dyckEquivWeaklyIncPF 8 fig2DyckPath).1 = ![0, 0, 1, 1, 1, 5, 6, 6] := by
  decide

/-- Weakly-decreasing parking function benchmark on `fig2DyckPath`:
`dyckEquivWeaklyDecPF 8 fig2DyckPath` equals `![6, 6, 5, 1, 1, 1, 0, 0]`
(1-indexed `(7, 7, 6, 2, 2, 2, 1, 1)`). -/
theorem dyckEquivWeaklyDecPF_fig2DyckPath :
    (dyckEquivWeaklyDecPF 8 fig2DyckPath).1 = ![6, 6, 5, 1, 1, 1, 0, 0] := by
  decide


end Papers.arxiv_2412_07873

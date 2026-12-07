module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajeet Kumar, Subhamoy Maitra, Somjit Roy,
   "Almost Perfect Mutually Unbiased Bases that are Sparse", arXiv:2402.03964 (v2),
   https://arxiv.org/abs/2402.03964v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.LatinSquare.Orthogonality
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2402_03964.DesignBounds

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Order.Lattice.Nat

/-!
# Mutually Orthogonal Latin Squares, Exact-Intersection RBDs, and Prime-Power ARBIBDs

Formalizes the maximum number $N(s)$ of mutually orthogonal Latin squares (MOLS) of order $s$
(Section 2.2), the bidirectional equivalence between $w$-MOLS$(s)$ and exact-intersection resolvable
block designs with $w + 2$ parallel classes on $s^2$ points with worked order-$5$ examples
(Section 3.1, Constructions 1–2, Lemmas 3–4, Examples 1–2), and prime-power affine resolvable
$(q^2, q, 1)$-BIBDs (Sections 2.1, 2.2, and 5.2) of `arXiv:2402.03964v2` under standard Lean axioms.

## Main declarations

- **Maximum MOLS count $N(s)$**: `maxMOLS`, `maxMOLS_le_sub_one`, `one_le_maxMOLS`,
  `exists_areMutuallyOrthogonal_maxMOLS`, `maxMOLS_eq_sub_one_of_isPrimePow`,
  `exists_complete_mols_of_isPrimePow`.
- **MOLS to RBD**: `molsRowClass`, `molsColClass`, `molsSymClass`, `rbdOfMOLS`, `rbdOfMOLSFin`,
  `isExactInterRBD_rbdOfMOLS`, `isExactInterRBD_rbdOfMOLSFin`, `isResolution_rbdOfMOLSFin`,
  `exists_exactInterRBD_maxMOLS`, `example1MOLS`, `isExactInterRBD_example1`, `example1_classes_eq`.
- **RBD to MOLS**: `refMatrixOfExactInterRBD`, `bijective_uncurry_refMatrixOfExactInterRBD`,
  `molsOfIndexedExactInterRBD`, `molsOfExactInterRBD`, `areMutuallyOrthogonal_molsOfExactInterRBD`,
  `exists_mols_iff_exists_exactInterRBD`, `example2RBD`, `isExactInterRBD_example2`,
  `molsOfIndexedExactInterRBD_example2`.
- **Prime-power ARBIBDs**: `IsExactInterRBD.isBIBD_biUnion`, `IsExactInterRBD.card_biUnion_eq`,
  `exists_arbibd_of_isPrimePow`.

## Source correspondence

- `main.tex` (`arXiv:2402.03964v2`):
  - Section 2.2 (lines 174–179): `maxMOLS`, `maxMOLS_le_sub_one`,
    `exists_areMutuallyOrthogonal_maxMOLS`, `maxMOLS_eq_sub_one_of_isPrimePow`.
  - Section 3.1, Construction 1 (, lines 223–265), Lemma 3
    (, lines 267–279), & Example 1 (, lines 282–322):
    `rbdOfMOLS`, `rbdOfMOLSFin`, `isExactInterRBD_rbdOfMOLS`, `isExactInterRBD_rbdOfMOLSFin`,
    `isResolution_rbdOfMOLSFin`, `example1MOLS`, `isExactInterRBD_example1`, `example1_classes_eq`.
  - Section 3.1, Construction 2 (, lines 325–353), Lemma 4
    (, lines 355–365), & Example 2 (lines 368–406): `refMatrixOfExactInterRBD`,
    `molsOfIndexedExactInterRBD`, `molsOfExactInterRBD`,
    `areMutuallyOrthogonal_molsOfExactInterRBD`, `exists_mols_iff_exists_exactInterRBD`,
    `example2RBD`, `isExactInterRBD_example2`, `molsOfIndexedExactInterRBD_example2`.
  - Sections 2.1, 5.1 & 5.2 (lines 170, 757, 781–790): `IsExactInterRBD.isBIBD_biUnion`,
    `exists_arbibd_of_isPrimePow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_03964

open Finset BlockDesign

/-! ### 1. Maximum Number $N(s)$ of MOLS of Order $s$ -/

section MaxMOLS

private def mapLatinSquare {α β : Type*} (e : α ≃ β) (L : LatinSquare α) : LatinSquare β where
  toFun x y := e (L (e.symm x) (e.symm y))
  row_bijective x := e.bijective.comp ((L.row_bijective (e.symm x)).comp e.symm.bijective)
  col_bijective y := e.bijective.comp ((L.col_bijective (e.symm y)).comp e.symm.bijective)

private lemma areMutuallyOrthogonal_reindex_map {ι κ α β : Type*} (f : κ ↪ ι) (e : α ≃ β)
    {L : ι → LatinSquare α} (hL : LatinSquare.AreMutuallyOrthogonal L) :
    LatinSquare.AreMutuallyOrthogonal (fun k ↦ mapLatinSquare e (L (f k))) := by
  intro j k hjk
  have h : (L (f j)).Orthogonal (L (f k)) := hL (f.injective.ne hjk)
  dsimp only; rw [LatinSquare.orthogonal_iff] at h ⊢
  exact (e.prodCongr e).bijective.comp (h.comp (e.symm.prodCongr e.symm).bijective)

/-- The maximum number $N(s)$ of mutually orthogonal Latin squares of order `s` (set to `0` for
`s < 2`, where `Fin s` is a subsingleton). -/
noncomputable def maxMOLS (s : ℕ) : ℕ :=
  if s < 2 then 0
  else sSup {w : ℕ | ∃ L : Fin w → LatinSquare (Fin s), LatinSquare.AreMutuallyOrthogonal L}

lemma maxMOLS_def (s : ℕ) :
    maxMOLS s = if s < 2 then 0 else
      sSup {w : ℕ | ∃ L : Fin w → LatinSquare (Fin s), LatinSquare.AreMutuallyOrthogonal L} := by
  rfl

/-- For `s < 2`, `maxMOLS s = 0`. -/
theorem maxMOLS_of_lt_two {s : ℕ} (hs : s < 2) : maxMOLS s = 0 := by simp [maxMOLS_def, hs]

@[simp] lemma maxMOLS_zero : maxMOLS 0 = 0 := maxMOLS_of_lt_two (by omega)
@[simp] lemma maxMOLS_one : maxMOLS 1 = 0 := maxMOLS_of_lt_two (by omega)

private lemma molsSizes_nonempty (s : ℕ) :
    {w : ℕ | ∃ L : Fin w → LatinSquare (Fin s), LatinSquare.AreMutuallyOrthogonal L}.Nonempty :=
  ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i⟩

private lemma bddAbove_molsSizes {s : ℕ} (hs : 2 ≤ s) :
    BddAbove {w : ℕ | ∃ L : Fin w → LatinSquare (Fin s), LatinSquare.AreMutuallyOrthogonal L} := by
  have : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.mpr hs
  refine ⟨s - 1, fun w ⟨L, hL⟩ ↦ ?_⟩
  have hle := LatinSquare.card_add_one_le_of_areMutuallyOrthogonal hL
  rw [Fintype.card_fin, Fintype.card_fin] at hle; omega

/-- Any `w`-MOLS(`s`) family (`2 ≤ s`) satisfies `w ≤ maxMOLS s`. -/
theorem le_maxMOLS_of_areMutuallyOrthogonal {s w : ℕ} (hs : 2 ≤ s)
    {L : Fin w → LatinSquare (Fin s)} (hL : LatinSquare.AreMutuallyOrthogonal L) :
    w ≤ maxMOLS s := by
  have hnot : ¬ s < 2 := by omega
  rw [maxMOLS_def]; simp only [hnot, ↓reduceIte]; exact le_csSup (bddAbove_molsSizes hs) ⟨L, hL⟩

/-- Upper bound $N(s) \le s - 1$ on the maximum number of MOLS of order `s`. -/
theorem maxMOLS_le_sub_one (s : ℕ) : maxMOLS s ≤ s - 1 := by
  by_cases hs : s < 2
  · rw [maxMOLS_of_lt_two hs]; omega
  · have : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.mpr (by omega)
    rw [maxMOLS_def]; simp only [hs, ↓reduceIte]
    refine csSup_le (molsSizes_nonempty s) fun w ⟨L, hL⟩ ↦ ?_
    have hle := LatinSquare.card_add_one_le_of_areMutuallyOrthogonal hL
    rw [Fintype.card_fin, Fintype.card_fin] at hle; omega

/-- Every nontrivial order `2 ≤ s` admits at least `1` Latin square, so `1 ≤ maxMOLS s`. -/
theorem one_le_maxMOLS {s : ℕ} (hs : 2 ≤ s) : 1 ≤ maxMOLS s := by
  have : NeZero s := ⟨by omega⟩
  exact le_maxMOLS_of_areMutuallyOrthogonal hs (L := fun _ : Fin 1 ↦ LatinSquare.add (Fin s))
    fun j k hjk ↦ False.elim (hjk (Subsingleton.elim j k))

/-- Attainment of `maxMOLS s`: for every `s : ℕ`, there exists a `maxMOLS s`-MOLS(`s`) family. -/
theorem exists_areMutuallyOrthogonal_maxMOLS (s : ℕ) :
    ∃ L : Fin (maxMOLS s) → LatinSquare (Fin s), LatinSquare.AreMutuallyOrthogonal L := by
  by_cases hs : s < 2
  · rw [maxMOLS_of_lt_two hs]; exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  · change maxMOLS s ∈ {w | ∃ L : Fin w → LatinSquare (Fin s), LatinSquare.AreMutuallyOrthogonal L}
    rw [maxMOLS_def]; simp only [hs, ↓reduceIte]
    exact Nat.sSup_mem (molsSizes_nonempty s) (bddAbove_molsSizes (by omega))

/-- Complete MOLS over prime-power orders: whenever `q` is a prime power, $N(q) = q - 1$. -/
theorem maxMOLS_eq_sub_one_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) : maxMOLS q = q - 1 := by
  apply le_antisymm (maxMOLS_le_sub_one q)
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have hq2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow hk.ne' p)
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  obtain ⟨ι, hιFin, L₀, hL₀, hcardι⟩ :=
    LatinSquare.exists_areMutuallyOrthogonal_card_add_one_eq (GaloisField p k)
  let _ : Fintype ι := hιFin
  have hcardGF : Fintype.card (GaloisField p k) = p ^ k :=
    (Nat.card_eq_fintype_card (α := GaloisField p k)).symm.trans (GaloisField.card p k hk.ne')
  let eK : GaloisField p k ≃ Fin (p ^ k) := Fintype.equivFinOfCardEq hcardGF
  let eι : Fin (p ^ k - 1) ≃ ι := (Fintype.equivFinOfCardEq (by omega : Fintype.card ι = _)).symm
  exact le_maxMOLS_of_areMutuallyOrthogonal hq2
    (areMutuallyOrthogonal_reindex_map eι.toEmbedding eK hL₀)

/-- Whenever `q` is a prime power, there exists a complete `(q - 1)`-MOLS(`q`) family. -/
theorem exists_complete_mols_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ L : Fin (q - 1) → LatinSquare (Fin q), LatinSquare.AreMutuallyOrthogonal L :=
  maxMOLS_eq_sub_one_of_isPrimePow hq ▸ exists_areMutuallyOrthogonal_maxMOLS q

end MaxMOLS

/-! ### 2. Construction 1, Lemma 3, and Example 1 (MOLS to Exact-Intersection RBD) -/

section MOLSToRBD

/-- The horizontal-row parallel class $P_0$ on `Fin s × Fin s`. -/
def molsRowClass (s : ℕ) : Finset (Finset (Fin s × Fin s)) :=
  (Finset.univ : Finset (Fin s)).image fun i ↦ (Finset.univ : Finset (Fin s)).image fun j ↦ (i, j)

lemma molsRowClass_def (s : ℕ) :
    molsRowClass s = (Finset.univ : Finset (Fin s)).image
      (fun i ↦ (Finset.univ : Finset (Fin s)).image (fun j ↦ (i, j))) := by rfl

/-- The vertical-column parallel class $P_\infty$ on `Fin s × Fin s`. -/
def molsColClass (s : ℕ) : Finset (Finset (Fin s × Fin s)) :=
  (Finset.univ : Finset (Fin s)).image fun j ↦ (Finset.univ : Finset (Fin s)).image fun i ↦ (i, j)

lemma molsColClass_def (s : ℕ) :
    molsColClass s = (Finset.univ : Finset (Fin s)).image
      (fun j ↦ (Finset.univ : Finset (Fin s)).image (fun i ↦ (i, j))) := by rfl

/-- The symbol-fiber parallel class $P_k$ on `Fin s × Fin s` associated to a Latin square `M`. -/
def molsSymClass {s : ℕ} (M : LatinSquare (Fin s)) : Finset (Finset (Fin s × Fin s)) :=
  (Finset.univ : Finset (Fin s)).image fun t ↦
    (Finset.univ : Finset (Fin s × Fin s)).filter fun p ↦ M p.1 p.2 = t

lemma molsSymClass_def {s : ℕ} (M : LatinSquare (Fin s)) :
    molsSymClass M = (Finset.univ : Finset (Fin s)).image
      (fun t ↦ (Finset.univ : Finset (Fin s × Fin s)).filter (fun p ↦ M p.1 p.2 = t)) := by rfl

section Construction1

variable {s w : ℕ}

/-- Converts `w` Latin squares of order `s` into `w + 2` block families `(P_0, P_∞, P_1, ..., P_w)`
on `Fin s × Fin s`. -/
def rbdOfMOLS (L : Fin w → LatinSquare (Fin s)) : Fin (w + 2) → Finset (Finset (Fin s × Fin s)) :=
  Fin.cases (molsRowClass s) (Fin.cases (molsColClass s) fun k ↦ molsSymClass (L k))

lemma rbdOfMOLS_def (L : Fin w → LatinSquare (Fin s)) :
    rbdOfMOLS L =
      Fin.cases (molsRowClass s) (Fin.cases (molsColClass s) fun k ↦ molsSymClass (L k)) := by rfl

@[simp] lemma rbdOfMOLS_zero (L : Fin w → LatinSquare (Fin s)) :
    rbdOfMOLS L 0 = molsRowClass s := by rw [rbdOfMOLS_def]; rfl

@[simp] lemma rbdOfMOLS_one (L : Fin w → LatinSquare (Fin s)) :
    rbdOfMOLS L 1 = molsColClass s := by
  have h1 : (1 : Fin (w + 2)) = (0 : Fin (w + 1)).succ :=
    Fin.ext (show 1 % (w + 2) = 1 from Nat.mod_eq_of_lt (by omega))
  rw [h1, rbdOfMOLS_def]; rfl

@[simp] lemma rbdOfMOLS_succ_succ (L : Fin w → LatinSquare (Fin s)) (k : Fin w) :
    rbdOfMOLS L k.succ.succ = molsSymClass (L k) := by rw [rbdOfMOLS_def]; rfl

/-- Transports `rbdOfMOLS L` to ground set `Fin (s * s)` via `finProdFinEquiv`. -/
def rbdOfMOLSFin (L : Fin w → LatinSquare (Fin s)) : Fin (w + 2) → Finset (Finset (Fin (s * s))) :=
  fun l ↦ (rbdOfMOLS L l).map finProdFinEquiv.finsetCongr.toEmbedding

lemma rbdOfMOLSFin_def (L : Fin w → LatinSquare (Fin s)) :
    rbdOfMOLSFin L = fun l ↦ (rbdOfMOLS L l).map finProdFinEquiv.finsetCongr.toEmbedding := by rfl

private def molsCoord (L : Fin w → LatinSquare (Fin s)) : Fin (w + 2) → Fin s × Fin s → Fin s :=
  Fin.cases Prod.fst (Fin.cases Prod.snd fun k p ↦ L k p.1 p.2)

private lemma rbdOfMOLS_eq_image_filter (L : Fin w → LatinSquare (Fin s)) (l : Fin (w + 2)) :
    rbdOfMOLS L l = (Finset.univ : Finset (Fin s)).image fun t ↦
      (Finset.univ : Finset (Fin s × Fin s)).filter fun p ↦ molsCoord L l p = t := by
  refine Fin.cases ?_ (Fin.cases ?_ fun _ ↦ rfl) l
  · rw [rbdOfMOLS_zero, molsRowClass_def]
    refine Finset.image_congr fun i _ ↦ ?_; ext ⟨x, y⟩; simp [molsCoord, eq_comm]
  · change molsColClass s = _; rw [molsColClass_def]
    refine Finset.image_congr fun j _ ↦ ?_; ext ⟨x, y⟩
    have h1 : (1 : Fin (w + 2)) = (0 : Fin (w + 1)).succ :=
      Fin.ext (show 1 % (w + 2) = 1 from Nat.mod_eq_of_lt (by omega))
    have hm : molsCoord L 1 (x, y) = y := by rw [h1]; rfl
    simp [hm, eq_comm]

private lemma bijective_pair_molsCoord {L : Fin w → LatinSquare (Fin s)}
    (hL : LatinSquare.AreMutuallyOrthogonal L) {l m : Fin (w + 2)} (hlm : l ≠ m) :
    Function.Bijective (fun p : Fin s × Fin s ↦ (molsCoord L l p, molsCoord L m p)) := by
  have hsymm {f g : Fin s × Fin s → Fin s} (h : Function.Bijective fun p ↦ (f p, g p)) :
      Function.Bijective fun p ↦ (g p, f p) := (Equiv.prodComm _ _).bijective.comp h
  have h0k (k : Fin w) : Function.Bijective fun p : Fin s × Fin s ↦ (p.1, L k p.1 p.2) :=
    Function.bijective_iff_has_inverse.mpr ⟨fun q ↦ (q.1, (L k).ldiv q.1 q.2),
      fun ⟨i, j⟩ ↦ Prod.ext rfl ((L k).ldiv_apply i j),
      fun ⟨i, t⟩ ↦ Prod.ext rfl ((L k).apply_ldiv i t)⟩
  have h1k (k : Fin w) : Function.Bijective fun p : Fin s × Fin s ↦ (p.2, L k p.1 p.2) :=
    Function.bijective_iff_has_inverse.mpr ⟨fun q ↦ ((L k).rdiv q.2 q.1, q.1),
      fun ⟨i, j⟩ ↦ Prod.ext ((L k).rdiv_apply i j) rfl,
      fun ⟨j, t⟩ ↦ Prod.ext rfl ((L k).apply_rdiv t j)⟩
  revert hlm
  refine Fin.cases ?_ (Fin.cases ?_ fun k₁ ↦ ?_) l <;>
    refine Fin.cases ?_ (Fin.cases ?_ fun k₂ ↦ ?_) m
  · exact fun h ↦ False.elim (h rfl)
  · exact fun _ ↦ Function.bijective_id
  · exact fun _ ↦ h0k k₂
  · exact fun _ ↦ hsymm Function.bijective_id
  · exact fun h ↦ False.elim (h rfl)
  · exact fun _ ↦ h1k k₂
  · exact fun _ ↦ hsymm (h0k k₁)
  · exact fun _ ↦ hsymm (h1k k₁)
  · exact fun hne ↦ LatinSquare.orthogonal_iff.mp
      (hL fun hEq ↦ hne (congrArg (Fin.succ ∘ Fin.succ) hEq))

private lemma card_and_inj_molsFiber (hs : 0 < s) {L : Fin w → LatinSquare (Fin s)}
    (hL : LatinSquare.AreMutuallyOrthogonal L) (l : Fin (w + 2)) :
    (∀ t : Fin s, #(Finset.univ.filter fun p : Fin s × Fin s ↦ molsCoord L l p = t) = s) ∧
      Function.Injective (fun t : Fin s ↦
        (Finset.univ : Finset (Fin s × Fin s)).filter fun p ↦ molsCoord L l p = t) := by
  have hlm : l ≠ if l = 0 then 1 else 0 := by
    split_ifs with hl
    · rw [hl]; exact fun h ↦ absurd (congrArg Fin.val h) (by simp)
    · exact hl
  let e := Equiv.ofBijective _ (bijective_pair_molsCoord hL hlm)
  have hfib (t : Fin s) :
      ((Finset.univ : Finset (Fin s × Fin s)).filter fun p ↦ molsCoord L l p = t) =
        (Finset.univ : Finset (Fin s)).map
          ⟨fun u ↦ e.symm (t, u), fun _ _ h ↦ (Prod.mk.inj (e.symm.injective h)).2⟩ := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun ht ↦ ⟨(e p).2, e.symm_apply_eq.mpr (Prod.ext ht.symm rfl)⟩,
      fun ⟨u, hu⟩ ↦ hu ▸ (Prod.mk.inj (e.apply_symm_apply (t, u))).1⟩
  refine ⟨fun t ↦ by rw [hfib t, Finset.card_map, Finset.card_univ, Fintype.card_fin],
    fun t₁ t₂ hEq ↦ ?_⟩
  have hm : e.symm (t₁, ⟨0, hs⟩) ∈
      (Finset.univ : Finset (Fin s × Fin s)).filter (fun p ↦ molsCoord L l p = t₂) := by
    dsimp only at hEq; rw [← hEq, hfib t₁]
    exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
  rw [Finset.mem_filter] at hm
  exact ((Prod.mk.inj (e.apply_symm_apply (t₁, ⟨0, hs⟩))).1).symm.trans hm.2

/-- Any `w`-MOLS(`s`) family (`0 < s`) yields an exact-intersection RBD on `Fin s × Fin s`. -/
theorem isExactInterRBD_rbdOfMOLS (hs : 0 < s) {L : Fin w → LatinSquare (Fin s)}
    (hL : LatinSquare.AreMutuallyOrthogonal L) : IsExactInterRBD s s (rbdOfMOLS L) := by
  let fib (l : Fin (w + 2)) (t : Fin s) : Finset (Fin s × Fin s) :=
    Finset.univ.filter fun p ↦ molsCoord L l p = t
  have hcls (l : Fin (w + 2)) :
      IsParallelClass (rbdOfMOLS L l) ∧ #(rbdOfMOLS L l) = s ∧ ∀ b ∈ rbdOfMOLS L l, #b = s := by
    obtain ⟨hcard, hinj⟩ := card_and_inj_molsFiber hs hL l
    rw [rbdOfMOLS_eq_image_filter]
    refine ⟨isParallelClass_iff_forall.mpr ⟨?_, ?_, ?_⟩,
      by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin], ?_⟩
    · intro b hb; rcases Finset.mem_image.mp hb with ⟨t, -, rfl⟩
      exact Finset.card_pos.mp (by rw [hcard t]; exact hs)
    · intro b₁ hb₁ b₂ hb₂ hne
      rcases Finset.mem_image.mp hb₁ with ⟨t₁, -, rfl⟩
      rcases Finset.mem_image.mp hb₂ with ⟨t₂, -, rfl⟩
      rw [Finset.disjoint_left]; intro p hp₁ hp₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact hne (congrArg (fib l) (hp₁.symm.trans hp₂))
    · exact fun p ↦ ⟨fib l (molsCoord L l p),
        Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp [fib]⟩
    · intro b hb; rcases Finset.mem_image.mp hb with ⟨t, -, rfl⟩; exact hcard t
  rw [isExactInterRBD_iff]
  refine ⟨fun l ↦ (hcls l).1, fun l ↦ (hcls l).2.1, fun l ↦ (hcls l).2.2,
    fun l m hlm b₁ hb₁ b₂ hb₂ ↦ ?_⟩
  rw [rbdOfMOLS_eq_image_filter] at hb₁ hb₂
  rcases Finset.mem_image.mp hb₁ with ⟨t₁, -, rfl⟩
  rcases Finset.mem_image.mp hb₂ with ⟨t₂, -, rfl⟩
  obtain ⟨p₀, hp₀, huniq⟩ := (bijective_pair_molsCoord hL hlm).existsUnique (t₁, t₂)
  refine Finset.card_eq_one.mpr ⟨p₀, ?_⟩
  ext p; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ ↦ huniq p (Prod.ext h1 h2),
    fun hp ↦ hp ▸ ⟨(Prod.mk.inj hp₀).1, (Prod.mk.inj hp₀).2⟩⟩

/-- Any `w`-MOLS(`s`) family (`0 < s`) induces an exact-intersection RBD with `w + 2` parallel
classes on `Fin (s * s)`. -/
theorem isExactInterRBD_rbdOfMOLSFin (hs : 0 < s) {L : Fin w → LatinSquare (Fin s)}
    (hL : LatinSquare.AreMutuallyOrthogonal L) : IsExactInterRBD s s (rbdOfMOLSFin L) :=
  (isExactInterRBD_rbdOfMOLS hs hL).map finProdFinEquiv

/-- For `2 ≤ s`, `rbdOfMOLS L` resolves `Finset.univ.biUnion (rbdOfMOLS L)` into `w + 2` classes. -/
theorem isResolution_rbdOfMOLS (hs : 2 ≤ s) {L : Fin w → LatinSquare (Fin s)}
    (hL : LatinSquare.AreMutuallyOrthogonal L) :
    IsResolution (Finset.univ.biUnion (rbdOfMOLS L)) (Finset.univ.image (rbdOfMOLS L)) ∧
      #(Finset.univ.image (rbdOfMOLS L)) = w + 2 := by
  simpa using (isExactInterRBD_rbdOfMOLS (by omega) hL).isUniformRBD.isResolution_biUnion
    (by omega) (by omega)

/-- For `2 ≤ s`, `rbdOfMOLSFin L` resolves `Finset.univ.biUnion (rbdOfMOLSFin L)` into `w + 2`
distinct parallel classes on `Fin (s * s)`. -/
theorem isResolution_rbdOfMOLSFin (hs : 2 ≤ s) {L : Fin w → LatinSquare (Fin s)}
    (hL : LatinSquare.AreMutuallyOrthogonal L) :
    IsResolution (Finset.univ.biUnion (rbdOfMOLSFin L)) (Finset.univ.image (rbdOfMOLSFin L)) ∧
      #(Finset.univ.image (rbdOfMOLSFin L)) = w + 2 := by
  simpa using (isExactInterRBD_rbdOfMOLSFin (by omega) hL).isUniformRBD.isResolution_biUnion
    (by omega) (by omega)

end Construction1

/-- For every `0 < s`, there exists an exact-intersection RBD on `Fin (s * s)` with `maxMOLS s + 2`
parallel classes of `s` blocks of size `s`. -/
theorem exists_exactInterRBD_maxMOLS {s : ℕ} (hs : 0 < s) :
    ∃ P : Fin (maxMOLS s + 2) → Finset (Finset (Fin (s * s))), IsExactInterRBD s s P :=
  let ⟨L, hL⟩ := exists_areMutuallyOrthogonal_maxMOLS s
  ⟨rbdOfMOLSFin L, isExactInterRBD_rbdOfMOLSFin hs hL⟩

/-- Concrete `2`-MOLS(`5`) family `(L_1, L_2)` with entries `i + j + 4` and `2 * i + j + 4`. -/
def example1MOLS : Fin 2 → LatinSquare (Fin 5)
  | 0 => ⟨fun i j ↦ i + j + 4, by decide, by decide⟩
  | 1 => ⟨fun i j ↦ 2 * i + j + 4, by decide, by decide⟩

/-- Entry evaluation of `example1MOLS`. -/
theorem example1MOLS_apply :
    (∀ i j : Fin 5, example1MOLS 0 i j = i + j + 4) ∧
      ∀ i j : Fin 5, example1MOLS 1 i j = 2 * i + j + 4 := by
  constructor <;> intro _ _ <;> rfl

/-- The pair `example1MOLS` forms a `2`-MOLS(`5`) family. -/
theorem areMutuallyOrthogonal_example1MOLS : LatinSquare.AreMutuallyOrthogonal example1MOLS := by
  have h01 : (example1MOLS 0).Orthogonal (example1MOLS 1) :=
    LatinSquare.orthogonal_iff.mpr (Function.bijective_iff_has_inverse.mpr
      ⟨fun q ↦ (q.2 - q.1, 2 * q.1 - q.2 + 1), by decide, by decide⟩)
  intro j k hjk; fin_cases j <;> fin_cases k
  · exact False.elim (hjk rfl)
  · exact h01
  · exact h01.symm
  · exact False.elim (hjk rfl)

/-- `rbdOfMOLSFin example1MOLS` is an exact-intersection RBD on `Fin 25` with `4` parallel classes
of `5` blocks of size `5`. -/
theorem isExactInterRBD_example1 :
    IsExactInterRBD 5 5 (rbdOfMOLSFin example1MOLS) ∧
      IsResolution (Finset.univ.biUnion (rbdOfMOLSFin example1MOLS))
        (Finset.univ.image (rbdOfMOLSFin example1MOLS)) ∧
      #(Finset.univ.image (rbdOfMOLSFin example1MOLS)) = 4 :=
  let hres := isResolution_rbdOfMOLSFin (by omega) areMutuallyOrthogonal_example1MOLS
  ⟨isExactInterRBD_rbdOfMOLSFin (by omega) areMutuallyOrthogonal_example1MOLS, hres.1, hres.2⟩

/-- Explicit verification of the `4` parallel classes `P_0, P_∞, P_1, P_2` of
`rbdOfMOLSFin example1MOLS`. -/
theorem example1_classes_eq :
    rbdOfMOLSFin example1MOLS 0 = {{0, 1, 2, 3, 4}, {5, 6, 7, 8, 9}, {10, 11, 12, 13, 14},
      {15, 16, 17, 18, 19}, {20, 21, 22, 23, 24}} ∧
    rbdOfMOLSFin example1MOLS 1 = {{0, 5, 10, 15, 20}, {1, 6, 11, 16, 21}, {2, 7, 12, 17, 22},
      {3, 8, 13, 18, 23}, {4, 9, 14, 19, 24}} ∧
    rbdOfMOLSFin example1MOLS 2 = {{1, 5, 14, 18, 22}, {2, 6, 10, 19, 23}, {3, 7, 11, 15, 24},
      {4, 8, 12, 16, 20}, {0, 9, 13, 17, 21}} ∧
    rbdOfMOLSFin example1MOLS 3 = {{1, 9, 12, 15, 23}, {2, 5, 13, 16, 24}, {3, 6, 14, 17, 20},
      {4, 7, 10, 18, 21}, {0, 8, 11, 19, 22}} := by decide

end MOLSToRBD

/-! ### 3. Construction 2, Lemma 4, MOLS-RBD Equivalence, and Example 2 -/

section RBDToMOLS

private lemma existsUnique_mem_cross {ι X : Type*} {k s : ℕ} {P : ι → Finset (Finset X)}
    (hP : IsExactInterRBD k s P) {l m : ι} (hlm : l ≠ m) {b₁ b₂ : Finset X}
    (hb₁ : b₁ ∈ P l) (hb₂ : b₂ ∈ P m) : ∃! x : X, x ∈ b₁ ∧ x ∈ b₂ := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hP.card_inter_eq_one hlm hb₁ hb₂)
  refine ⟨x, Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x), fun y hy ↦ ?_⟩
  have hy_inter : y ∈ b₁ ∩ b₂ := Finset.mem_inter.mpr hy
  rwa [hx, Finset.mem_singleton] at hy_inter

private lemma zero_ne_one_fin_add_two (w : ℕ) : (0 : Fin (w + 2)) ≠ 1 :=
  fun h ↦ absurd (congrArg Fin.val h) (by simp)

private lemma existsUnique_block_index {X : Type*} {s : ℕ} {C : Finset (Finset X)}
    (hC : IsParallelClass C) (e : Fin s ≃ C) (x : X) : ∃! t : Fin s, x ∈ (e t).1 := by
  obtain ⟨B, ⟨hB, hxB⟩, huniq⟩ := hC.existsUnique_mem x
  exact ⟨e.symm ⟨B, hB⟩, by simp [hxB],
    fun t ht ↦ e.eq_symm_apply.mpr (Subtype.ext (huniq (e t).1 ⟨(e t).2, ht⟩))⟩

section Construction2

variable {X : Type*} {s w : ℕ} {P : Fin (w + 2) → Finset (Finset X)}

/-- The `s × s` reference matrix $M_{\mathrm{ref}}$ of an indexed exact-intersection RBD, assigning
`(i, j)` to the unique point in `(b 0 i).1 ∩ (b 1 j).1`. -/
noncomputable def refMatrixOfExactInterRBD (hP : IsExactInterRBD s s P)
    (b : ∀ l : Fin (w + 2), Fin s ≃ P l) (i j : Fin s) : X :=
  (existsUnique_mem_cross hP (zero_ne_one_fin_add_two w) (b 0 i).2 (b 1 j).2).choose

/-- Every cell `refMatrixOfExactInterRBD hP b i j` belongs to `(b 0 i).1` and `(b 1 j).1`. -/
theorem refMatrixOfExactInterRBD_mem (hP : IsExactInterRBD s s P)
    (b : ∀ l : Fin (w + 2), Fin s ≃ P l) (i j : Fin s) :
    refMatrixOfExactInterRBD hP b i j ∈ (b 0 i).1 ∧
      refMatrixOfExactInterRBD hP b i j ∈ (b 1 j).1 :=
  (existsUnique_mem_cross hP (zero_ne_one_fin_add_two w) (b 0 i).2 (b 1 j).2).choose_spec.1

/-- Characterization of `refMatrixOfExactInterRBD hP b i j = x` by membership in `(b 0 i).1` and
`(b 1 j).1`. -/
theorem refMatrixOfExactInterRBD_eq_iff (hP : IsExactInterRBD s s P)
    (b : ∀ l : Fin (w + 2), Fin s ≃ P l) (i j : Fin s) (x : X) :
    refMatrixOfExactInterRBD hP b i j = x ↔ x ∈ (b 0 i).1 ∧ x ∈ (b 1 j).1 :=
  ⟨fun h ↦ h ▸ refMatrixOfExactInterRBD_mem hP b i j, fun hx ↦
    ((existsUnique_mem_cross hP (zero_ne_one_fin_add_two w) (b 0 i).2 (b 1 j).2).choose_spec.2
      x hx).symm⟩

/-- Every element of `X` appears once in `refMatrixOfExactInterRBD hP b`. -/
theorem bijective_uncurry_refMatrixOfExactInterRBD (hP : IsExactInterRBD s s P)
    (b : ∀ l : Fin (w + 2), Fin s ≃ P l) :
    Function.Bijective (Function.uncurry (refMatrixOfExactInterRBD hP b)) := by
  have hP0 := hP.isUniformRBD.isParallelClass 0
  have hP1 := hP.isUniformRBD.isParallelClass 1
  refine ⟨?_, fun x ↦ ?_⟩
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
    obtain ⟨hm0₁, hm1₁⟩ := refMatrixOfExactInterRBD_mem hP b i₁ j₁
    obtain ⟨hm0₂, hm1₂⟩ := refMatrixOfExactInterRBD_mem hP b i₂ j₂
    dsimp [Function.uncurry] at hEq; rw [hEq] at hm0₁ hm1₁
    exact Prod.ext
      ((b 0).injective (Subtype.ext (hP0.eq_of_mem (b 0 i₁).2 (b 0 i₂).2 hm0₁ hm0₂)))
      ((b 1).injective (Subtype.ext (hP1.eq_of_mem (b 1 j₁).2 (b 1 j₂).2 hm1₁ hm1₂)))
  · obtain ⟨B₀, hB₀, hx₀⟩ := (isParallelClass_iff.mp hP0).2.2 x
    obtain ⟨B₁, hB₁, hx₁⟩ := (isParallelClass_iff.mp hP1).2.2 x
    exact ⟨((b 0).symm ⟨B₀, hB₀⟩, (b 1).symm ⟨B₁, hB₁⟩),
      (refMatrixOfExactInterRBD_eq_iff hP b _ _ x).mpr (by simp [hx₀, hx₁])⟩

private noncomputable def molsEntry (hP : IsExactInterRBD s s P)
    (b : ∀ l : Fin (w + 2), Fin s ≃ P l) (k : Fin w) (i j : Fin s) : Fin s :=
  (existsUnique_block_index (hP.isUniformRBD.isParallelClass k.succ.succ) (b k.succ.succ)
    (refMatrixOfExactInterRBD hP b i j)).choose

private lemma molsEntry_eq_iff (hP : IsExactInterRBD s s P)
    (b : ∀ l : Fin (w + 2), Fin s ≃ P l) (k : Fin w) (i j t : Fin s) :
    molsEntry hP b k i j = t ↔ refMatrixOfExactInterRBD hP b i j ∈ (b k.succ.succ t).1 :=
  let hex := existsUnique_block_index (hP.isUniformRBD.isParallelClass k.succ.succ)
    (b k.succ.succ) (refMatrixOfExactInterRBD hP b i j)
  ⟨fun h ↦ h ▸ hex.choose_spec.1, fun ht ↦ (hex.choose_spec.2 t ht).symm⟩

private lemma not_two_mem_cross (hP : IsExactInterRBD s s P) {l m : Fin (w + 2)} (hlm : l ≠ m)
    {b₁ b₂ : Finset X} (hb₁ : b₁ ∈ P l) (hb₂ : b₂ ∈ P m) {x₁ x₂ : X} (hne : x₁ ≠ x₂)
    (hx₁ : x₁ ∈ b₁ ∧ x₁ ∈ b₂) (hx₂ : x₂ ∈ b₁ ∧ x₂ ∈ b₂) : False := by
  classical
  have h1 := hP.card_inter_eq_one hlm hb₁ hb₂
  have h2 : 1 < #(b₁ ∩ b₂) := Finset.one_lt_card.mpr
    ⟨x₁, Finset.mem_inter.mpr hx₁, x₂, Finset.mem_inter.mpr hx₂, hne⟩
  omega

private lemma isLatinRectangle_molsEntry (hP : IsExactInterRBD s s P)
    (b : ∀ l : Fin (w + 2), Fin s ≃ P l) (k : Fin w) : IsLatinRectangle (molsEntry hP b k) := by
  have hbij := bijective_uncurry_refMatrixOfExactInterRBD hP b
  refine isLatinRectangle_iff.mpr ⟨fun i j₁ j₂ hEq ↦ ?_, fun j i₁ i₂ hEq ↦ ?_⟩
  · by_contra hj
    exact not_two_mem_cross hP (fun h ↦ absurd (congrArg Fin.val h) (by simp))
      (b k.succ.succ (molsEntry hP b k i j₁)).2 (b 0 i).2 (fun hx ↦ hj (Prod.mk.inj (hbij.1 hx)).2)
      ⟨(molsEntry_eq_iff hP b k i j₁ _).mp rfl, (refMatrixOfExactInterRBD_mem hP b i j₁).1⟩
      ⟨(molsEntry_eq_iff hP b k i j₂ _).mp hEq.symm, (refMatrixOfExactInterRBD_mem hP b i j₂).1⟩
  · by_contra hi
    exact not_two_mem_cross hP (fun h ↦ absurd (congrArg Fin.val h) (by simp))
      (b k.succ.succ (molsEntry hP b k i₁ j)).2 (b 1 j).2 (fun hx ↦ hi (Prod.mk.inj (hbij.1 hx)).1)
      ⟨(molsEntry_eq_iff hP b k i₁ j _).mp rfl, (refMatrixOfExactInterRBD_mem hP b i₁ j).2⟩
      ⟨(molsEntry_eq_iff hP b k i₂ j _).mp hEq.symm, (refMatrixOfExactInterRBD_mem hP b i₂ j).2⟩

/-- Constructs `w` Latin squares of order `s` from an exact-intersection RBD `P` with `w + 2`
parallel classes and explicit block numberings `b`. -/
noncomputable def molsOfIndexedExactInterRBD (hP : IsExactInterRBD s s P)
    (b : ∀ l : Fin (w + 2), Fin s ≃ P l) (k : Fin w) : LatinSquare (Fin s) :=
  LatinSquare.ofIsLatinRectangle (isLatinRectangle_molsEntry hP b k)

/-- Entry characterization: `molsOfIndexedExactInterRBD hP b k i j = t` iff
`refMatrixOfExactInterRBD hP b i j ∈ (b (k + 2) t).1`. -/
theorem molsOfIndexedExactInterRBD_apply_eq_iff (hP : IsExactInterRBD s s P)
    (b : ∀ l : Fin (w + 2), Fin s ≃ P l) (k : Fin w) (i j t : Fin s) :
    molsOfIndexedExactInterRBD hP b k i j = t ↔
      refMatrixOfExactInterRBD hP b i j ∈ (b k.succ.succ t).1 := by
  change LatinSquare.ofIsLatinRectangle _ i j = t ↔ _
  rw [LatinSquare.ofIsLatinRectangle_apply]; exact molsEntry_eq_iff hP b k i j t

/-- The `w` Latin squares produced by `molsOfIndexedExactInterRBD hP b` are mutually orthogonal. -/
theorem areMutuallyOrthogonal_molsOfIndexedExactInterRBD (hP : IsExactInterRBD s s P)
    (b : ∀ l : Fin (w + 2), Fin s ≃ P l) :
    LatinSquare.AreMutuallyOrthogonal (molsOfIndexedExactInterRBD hP b) := by
  have hbij := bijective_uncurry_refMatrixOfExactInterRBD hP b
  intro k m hkm; rw [LatinSquare.orthogonal_iff_injective]
  rintro ⟨i, j⟩ ⟨u, v⟩ hEq; by_contra huv; obtain ⟨hp, hq⟩ := Prod.mk.inj hEq
  exact not_two_mem_cross hP (fun h ↦ hkm (Fin.succ_injective _ (Fin.succ_injective _ h)))
    (b k.succ.succ (molsOfIndexedExactInterRBD hP b k i j)).2
    (b m.succ.succ (molsOfIndexedExactInterRBD hP b m i j)).2 (fun hx ↦ huv (hbij.1 hx))
    ⟨(molsOfIndexedExactInterRBD_apply_eq_iff hP b k i j _).mp rfl,
      (molsOfIndexedExactInterRBD_apply_eq_iff hP b m i j _).mp rfl⟩
    ⟨(molsOfIndexedExactInterRBD_apply_eq_iff hP b k u v _).mp hp.symm,
      (molsOfIndexedExactInterRBD_apply_eq_iff hP b m u v _).mp hq.symm⟩

/-- Converts any exact-intersection RBD `P` with `w + 2` parallel classes of `s` blocks of size `s`
into a `w`-element family of Latin squares of order `s`. -/
noncomputable def molsOfExactInterRBD (hP : IsExactInterRBD s s P) : Fin w → LatinSquare (Fin s) :=
  molsOfIndexedExactInterRBD hP fun l ↦
    (Fintype.equivFinOfCardEq ((Fintype.card_coe (P l)).trans (hP.isUniformRBD.card_class l))).symm

/-- Any exact-intersection RBD with `w + 2` parallel classes of `s` blocks of size `s` constructs a
`w`-MOLS(`s`) family via `molsOfExactInterRBD`. -/
theorem areMutuallyOrthogonal_molsOfExactInterRBD (hP : IsExactInterRBD s s P) :
    LatinSquare.AreMutuallyOrthogonal (molsOfExactInterRBD hP) :=
  areMutuallyOrthogonal_molsOfIndexedExactInterRBD hP _

/-- Existence of an exact-intersection RBD with `w + 2` parallel classes of `s` blocks of size `s`
implies existence of `w`-MOLS(`s`). -/
theorem exists_areMutuallyOrthogonal_of_isExactInterRBD (hP : IsExactInterRBD s s P) :
    ∃ L : Fin w → LatinSquare (Fin s), LatinSquare.AreMutuallyOrthogonal L :=
  ⟨molsOfExactInterRBD hP, areMutuallyOrthogonal_molsOfExactInterRBD hP⟩

end Construction2

/-- Equivalence between `w`-MOLS(`s`) and exact-intersection RBDs on `Fin (s * s)` with `w + 2`
parallel classes (`0 < s`). -/
theorem exists_mols_iff_exists_exactInterRBD {s w : ℕ} (hs : 0 < s) :
    (∃ L : Fin w → LatinSquare (Fin s), LatinSquare.AreMutuallyOrthogonal L) ↔
      ∃ P : Fin (w + 2) → Finset (Finset (Fin (s * s))), IsExactInterRBD s s P :=
  ⟨fun ⟨L, hL⟩ ↦ ⟨rbdOfMOLSFin L, isExactInterRBD_rbdOfMOLSFin hs hL⟩,
    fun ⟨_, hP⟩ ↦ exists_areMutuallyOrthogonal_of_isExactInterRBD hP⟩

/-- Round-trip property: equipping `rbdOfMOLSFin L` (`0 < s`) with its natural row, column, and
symbol block numberings recovers `L` under `molsOfIndexedExactInterRBD`. -/
theorem molsOfIndexedExactInterRBD_rbdOfMOLSFin {s w : ℕ} (hs : 0 < s)
    {L : Fin w → LatinSquare (Fin s)} (hL : LatinSquare.AreMutuallyOrthogonal L) :
    ∃ b : ∀ l : Fin (w + 2), Fin s ≃ rbdOfMOLSFin L l,
      (∀ i j : Fin s, refMatrixOfExactInterRBD (isExactInterRBD_rbdOfMOLSFin hs hL) b i j =
        finProdFinEquiv (i, j)) ∧
      molsOfIndexedExactInterRBD (isExactInterRBD_rbdOfMOLSFin hs hL) b = L := by
  let blk (l : Fin (w + 2)) (t : Fin s) : Finset (Fin (s * s)) :=
    finProdFinEquiv.finsetCongr (Finset.univ.filter fun p ↦ molsCoord L l p = t)
  have hmem_blk (l : Fin (w + 2)) (t : Fin s) : blk l t ∈ rbdOfMOLSFin L l := by
    rw [rbdOfMOLSFin_def]; dsimp only; rw [rbdOfMOLS_eq_image_filter]
    exact Finset.mem_map_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  have hbij_blk (l : Fin (w + 2)) :
      Function.Bijective (fun t : Fin s ↦ (⟨blk l t, hmem_blk l t⟩ : rbdOfMOLSFin L l)) := by
    obtain ⟨-, hinj⟩ := card_and_inj_molsFiber hs hL l
    refine ⟨fun t₁ t₂ hEq ↦ hinj (finProdFinEquiv.finsetCongr.injective (congrArg Subtype.val hEq)),
      fun ⟨B, hB⟩ ↦ ?_⟩
    have hB' := hB; rw [rbdOfMOLSFin_def] at hB'; dsimp only at hB'
    rw [rbdOfMOLS_eq_image_filter] at hB'
    rcases Finset.mem_map.mp hB' with ⟨_, hB₀, rfl⟩
    rcases Finset.mem_image.mp hB₀ with ⟨t, -, rfl⟩; exact ⟨t, rfl⟩
  let b : ∀ l : Fin (w + 2), Fin s ≃ rbdOfMOLSFin L l := fun l ↦ Equiv.ofBijective _ (hbij_blk l)
  have hmem_iff (l : Fin (w + 2)) (t : Fin s) (p : Fin s × Fin s) :
      finProdFinEquiv p ∈ (b l t).1 ↔ molsCoord L l p = t := by
    change finProdFinEquiv p ∈ ((Finset.univ : Finset (Fin s × Fin s)).filter
      fun q ↦ molsCoord L l q = t).map finProdFinEquiv.toEmbedding ↔ _; simp
  have href (i j : Fin s) : refMatrixOfExactInterRBD (isExactInterRBD_rbdOfMOLSFin hs hL) b i j =
      finProdFinEquiv (i, j) := by
    rw [refMatrixOfExactInterRBD_eq_iff, hmem_iff 0 i (i, j), hmem_iff 1 j (i, j)]
    have h1 : (1 : Fin (w + 2)) = (0 : Fin (w + 1)).succ :=
      Fin.ext (show 1 % (w + 2) = 1 from Nat.mod_eq_of_lt (by omega))
    rw [h1]; exact ⟨rfl, rfl⟩
  refine ⟨b, href, funext fun k ↦ LatinSquare.ext fun i j ↦ ?_⟩
  rw [molsOfIndexedExactInterRBD_apply_eq_iff, href i j, hmem_iff k.succ.succ (L k i j) (i, j)]; rfl

/-- Explicit `4`-class exact-intersection RBD on `0`-indexed `Fin 25`, distinct from
`rbdOfMOLSFin example1MOLS`. -/
def example2RBD : Fin 4 → Finset (Finset (Fin 25))
  | 0 => {{0, 1, 2, 3, 4}, {5, 6, 7, 8, 9}, {10, 11, 12, 13, 14},
          {15, 16, 17, 18, 19}, {20, 21, 22, 23, 24}}
  | 1 => {{0, 5, 10, 15, 20}, {1, 6, 11, 16, 21}, {2, 7, 12, 17, 22},
          {3, 8, 13, 18, 23}, {4, 9, 14, 19, 24}}
  | 2 => {{0, 8, 11, 19, 22}, {1, 9, 12, 15, 23}, {2, 5, 13, 16, 24},
          {3, 6, 14, 17, 20}, {4, 7, 10, 18, 21}}
  | 3 => {{0, 6, 12, 18, 24}, {1, 7, 13, 19, 20}, {2, 8, 14, 15, 21},
          {3, 9, 10, 16, 22}, {4, 5, 11, 17, 23}}

private def example2LinearMOLS : Fin 2 → LatinSquare (Fin 5)
  | 0 => ⟨fun i j ↦ 2 * i + j, by decide, by decide⟩
  | 1 => ⟨fun i j ↦ 4 * i + j, by decide, by decide⟩

private lemma areMutuallyOrthogonal_example2LinearMOLS :
    LatinSquare.AreMutuallyOrthogonal example2LinearMOLS := by
  have h01 : (example2LinearMOLS 0).Orthogonal (example2LinearMOLS 1) :=
    LatinSquare.orthogonal_iff.mpr (Function.bijective_iff_has_inverse.mpr
      ⟨fun q ↦ (3 * (q.2 - q.1), 2 * q.1 - q.2), by decide, by decide⟩)
  intro j k hjk; fin_cases j <;> fin_cases k
  · exact False.elim (hjk rfl)
  · exact h01
  · exact h01.symm
  · exact False.elim (hjk rfl)

private lemma example2RBD_eq_rbdOfMOLSFin : example2RBD = rbdOfMOLSFin example2LinearMOLS := by
  ext l : 1; fin_cases l <;> decide

/-- `example2RBD` is an exact-intersection RBD on `Fin 25` with `4` parallel classes of `5` blocks
of size `5`, distinct from `rbdOfMOLSFin example1MOLS`. -/
theorem isExactInterRBD_example2 :
    IsExactInterRBD 5 5 example2RBD ∧ example2RBD ≠ rbdOfMOLSFin example1MOLS := by
  refine ⟨example2RBD_eq_rbdOfMOLSFin ▸
    isExactInterRBD_rbdOfMOLSFin (by omega) areMutuallyOrthogonal_example2LinearMOLS, fun hEq ↦ ?_⟩
  have h3 := congrFun hEq 3; revert h3; decide

/-- Applying `molsOfIndexedExactInterRBD` to `example2RBD` yields the linear `2`-MOLS(`5`) pair with
entries `2 * i + j` and `4 * i + j` in `Fin 5`. -/
theorem molsOfIndexedExactInterRBD_example2 :
    ∃ b : ∀ l : Fin 4, Fin 5 ≃ example2RBD l,
      LatinSquare.AreMutuallyOrthogonal
        (molsOfIndexedExactInterRBD isExactInterRBD_example2.1 b) ∧
      (∀ i j : Fin 5, molsOfIndexedExactInterRBD isExactInterRBD_example2.1 b 0 i j = 2 * i + j) ∧
      (∀ i j : Fin 5,
        molsOfIndexedExactInterRBD isExactInterRBD_example2.1 b 1 i j = 4 * i + j) := by
  suffices ∀ (P : Fin 4 → Finset (Finset (Fin 25))) (hEq : P = rbdOfMOLSFin example2LinearMOLS)
      (hP : IsExactInterRBD 5 5 P), ∃ b : ∀ l : Fin 4, Fin 5 ≃ P l,
        LatinSquare.AreMutuallyOrthogonal (molsOfIndexedExactInterRBD hP b) ∧
        (∀ i j : Fin 5, molsOfIndexedExactInterRBD hP b 0 i j = 2 * i + j) ∧
        ∀ i j : Fin 5, molsOfIndexedExactInterRBD hP b 1 i j = 4 * i + j from
    this example2RBD example2RBD_eq_rbdOfMOLSFin isExactInterRBD_example2.1
  rintro _ rfl hP
  obtain ⟨b, -, hbL⟩ :=
    molsOfIndexedExactInterRBD_rbdOfMOLSFin (by omega) areMutuallyOrthogonal_example2LinearMOLS
  exact ⟨b, areMutuallyOrthogonal_molsOfIndexedExactInterRBD hP b,
    fun i j ↦ congrArg (fun M ↦ M 0 i j) hbL, fun i j ↦ congrArg (fun M ↦ M 1 i j) hbL⟩

end RBDToMOLS

/-! ### 4. Prime-Power Affine Resolvable `(q^2, q, 1)`-BIBDs -/

section PrimePowerARBIBD

/-- Reindexing the parallel classes of an exact-intersection RBD along `e : ι' ≃ ι` preserves its
parameters. -/
lemma IsExactInterRBD.comp_equiv {ι ι' X : Type*} (e : ι' ≃ ι) {k s : ℕ}
    {P : ι → Finset (Finset X)} (hP : IsExactInterRBD k s P) : IsExactInterRBD k s (P ∘ e) := by
  rw [isExactInterRBD_def] at hP ⊢
  exact ⟨fun l ↦ hP.1 (e l), fun l ↦ hP.2.1 (e l), fun l ↦ hP.2.2.1 (e l),
    fun l m hlm ↦ hP.2.2.2 (e l) (e m) (e.injective.ne hlm)⟩

/-- In an exact-intersection RBD with `2 ≤ k`, the union of all `Fintype.card ι` parallel classes
has `Fintype.card ι * s` blocks. -/
theorem IsExactInterRBD.card_biUnion_eq {ι X : Type*} [Fintype ι] [DecidableEq X] {k s : ℕ}
    {P : ι → Finset (Finset X)} (hP : IsExactInterRBD k s P) (hk : 2 ≤ k) :
    #(Finset.univ.biUnion P) = Fintype.card ι * s := by
  have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint P :=
    fun _ _ _ _ hlm ↦ hP.isUniformRBD.disjoint_classes_of_lt (by omega) hlm
  rw [Finset.card_biUnion hdisj, Finset.sum_const_nat (fun l _ ↦ hP.isUniformRBD.card_class l),
    Finset.card_univ]

/-- Any exact-intersection RBD `P : ι → Finset (Finset X)` of `q + 1` parallel classes of `q` blocks
of size `q` (`Fintype.card ι = q + 1`) forms a `(q * q, q, 1)`-BIBD on `Finset.univ.biUnion P`. -/
theorem IsExactInterRBD.isBIBD_biUnion {ι X : Type*} [Fintype X] [Fintype ι] [DecidableEq X]
    {q : ℕ} {P : ι → Finset (Finset X)} (hP : IsExactInterRBD q q P)
    (hι : Fintype.card ι = q + 1) : (Finset.univ.biUnion P).IsBIBD (q * q) q 1 := by
  obtain ⟨l₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  have hcardX : Fintype.card X = q * q := hP.isUniformRBD.card_ground_eq l₀
  rw [Finset.isBIBD_iff]
  refine ⟨hcardX, Nat.one_pos, fun β hβ ↦ ?_, fun T hT ↦ ?_⟩
  · rcases Finset.mem_biUnion.mp hβ with ⟨l, -, hβl⟩; exact hP.isUniformRBD.card_block hβl
  · by_cases hq : q < 2
    · have hle : #T ≤ Fintype.card X := (Finset.card_le_card (Finset.subset_univ T)).trans (by simp)
      have hqq : q * q ≤ 1 := by interval_cases q <;> decide
      omega
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT
      let bOf (l : ι) : Finset X := ((hP.isUniformRBD.isParallelClass l).existsUnique_mem x).choose
      have hbOf_mem (l : ι) : bOf l ∈ P l ∧ x ∈ bOf l :=
        ((hP.isUniformRBD.isParallelClass l).existsUnique_mem x).choose_spec.1
      have hbOf_eq (l : ι) (b : Finset X) (hb : b ∈ P l ∧ x ∈ b) : b = bOf l :=
        ((hP.isUniformRBD.isParallelClass l).existsUnique_mem x).choose_spec.2 b hb
      let rest (l : ι) : Finset X := (bOf l).erase x
      have hrest_disj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint rest := by
        intro l _ m _ hlm; rw [Function.onFun, Finset.disjoint_left]; intro z hz₁ hz₂
        rw [Finset.mem_erase] at hz₁ hz₂
        have h1 : #(bOf l ∩ bOf m) = 1 := hP.card_inter_eq_one hlm (hbOf_mem l).1 (hbOf_mem m).1
        have h2 : 1 < #(bOf l ∩ bOf m) := Finset.one_lt_card.mpr
          ⟨z, Finset.mem_inter.mpr ⟨hz₁.2, hz₂.2⟩,
            x, Finset.mem_inter.mpr ⟨(hbOf_mem l).2, (hbOf_mem m).2⟩, hz₁.1⟩
        omega
      have hrest_sub : Finset.univ.biUnion rest ⊆ (Finset.univ : Finset X).erase x := fun z hz ↦ by
        rcases Finset.mem_biUnion.mp hz with ⟨l, -, hzl⟩
        exact Finset.erase_subset_erase x (Finset.subset_univ _) hzl
      have hcard_union : #(Finset.univ.biUnion rest) = #((Finset.univ : Finset X).erase x) := by
        rw [Finset.card_biUnion hrest_disj, Finset.sum_const_nat fun l _ ↦ by
            rw [Finset.card_erase_of_mem (hbOf_mem l).2, hP.isUniformRBD.card_block (hbOf_mem l).1],
          Finset.card_univ, hι, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
          hcardX]
        zify [show 1 ≤ q by omega, show 1 ≤ q * q by nlinarith]; ring
      have hy_mem : y ∈ Finset.univ.biUnion rest := by
        rw [Finset.eq_of_subset_of_card_le hrest_sub hcard_union.ge]
        exact Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
      rcases Finset.mem_biUnion.mp hy_mem with ⟨l₁, -, hyl₁⟩
      refine Finset.card_eq_one.mpr ⟨bOf l₁, ?_⟩
      ext b; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_singleton]
      refine ⟨?_, fun hbEq ↦ hbEq ▸
        ⟨⟨l₁, (hbOf_mem l₁).1⟩, (hbOf_mem l₁).2, (Finset.mem_erase.mp hyl₁).2⟩⟩
      rintro ⟨⟨l, hbl⟩, hxb, hyb⟩
      have hb_eq : b = bOf l := hbOf_eq l b ⟨hbl, hxb⟩
      subst hb_eq
      have hl_eq : l = l₁ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hrest_disj (Finset.mem_univ l) (Finset.mem_univ l₁) hne)
          (Finset.mem_erase.mpr ⟨hxy.symm, hyb⟩) hyl₁
      rw [hl_eq]

/-- For every prime power `q`, there exists an affine resolvable `(q * q, q, 1)`-BIBD on
`Fin (q * q)` presented as `q + 1` parallel classes `P` satisfying `IsExactInterRBD q q P`,
`IsResolution`, `#(Finset.univ.image P) = q + 1`, and `(Finset.univ.biUnion P).IsBIBD (q * q) q 1`.
-/
theorem exists_arbibd_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ P : Fin (q + 1) → Finset (Finset (Fin (q * q))),
      IsExactInterRBD q q P ∧ IsResolution (Finset.univ.biUnion P) (Finset.univ.image P) ∧
      #(Finset.univ.image P) = q + 1 ∧ (Finset.univ.biUnion P).IsBIBD (q * q) q 1 := by
  have hq2 : 2 ≤ q := hq.two_le
  obtain ⟨L, hL⟩ := exists_complete_mols_of_isPrimePow hq
  let e : Fin (q + 1) ≃ Fin ((q - 1) + 2) := finCongr (by omega)
  let P : Fin (q + 1) → Finset (Finset (Fin (q * q))) := rbdOfMOLSFin L ∘ e
  have hP : IsExactInterRBD q q P := (isExactInterRBD_rbdOfMOLSFin (by omega) hL).comp_equiv e
  have hres := hP.isUniformRBD.isResolution_biUnion (by omega) (by omega)
  rw [Fintype.card_fin] at hres
  exact ⟨P, hP, hres.1, hres.2, hP.isBIBD_biUnion (Fintype.card_fin (q + 1))⟩

end PrimePowerARBIBD

end Papers.arxiv_2402_03964

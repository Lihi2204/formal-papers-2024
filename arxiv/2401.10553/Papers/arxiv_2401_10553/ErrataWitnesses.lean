module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Malbos, Tanguy Massacrier, Georg
   Struth, "Single-set cubical categories and their formalisation with a proof assistant
   (extended version)", arXiv:2401.10553 (v3), https://arxiv.org/abs/2401.10553. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10553.AbelianCubicalNerve
public import Papers.arxiv_2401_10553.EquivalenceConnFunctors
public import Papers.arxiv_2401_10553.EquivalenceConnInv
public import Papers.arxiv_2401_10553.GroupCubicalNerve
public import Papers.arxiv_2401_10553.QuadCubeConnBase

import Mathlib.GroupTheory.Perm.Basic

/-!
# Counterexamples for Source Discrepancies (`arXiv:2401.10553v3`)

This module proves compiling counterexamples on non-degenerate cubical structures witnessing five
discrepancies in `formal_arXiv_ExtendedVersion_V1.tex`
(`arXiv:2401.10553v3`), matching `README.md#formalization-notes`:

1. **Erratum 1**: omitting the 3-connection associativity axiom
   `conn_assoc'` allows the $(\omega, 0)$-groupoid `fsgBaseObj quadCubeConnBase` to satisfy all
   published single-set connection axioms while violating `conn_assoc'` and failing
   `ClassCubOmegaConnCat.conn_conn_eq'` under `fcgBaseObj`.
2. **Erratum 2** (`\label{L:LemmaInvConnProp0}` (i), L1412): assuming `x ∈ S^i` instead of
   `x ∈ S^j` fails on `abelianCubicalNerve ℤ` via `FSG`.
3. **Erratum 3** (`\label{I:PropRiCompatFace}` (iii) L1545 and (iv) L1546): omitting `j ≠ i` in
   (iii) and `j + 1 ≠ i` in (iv) fails on `(FSGInv 0).obj (abelianCubicalNerve ℤ)`.
4. **Erratum 4** (`\label{SSS:DefClassCubCat}` (v), L1688): omitting `i ≠ j` in the interchange
   law fails on `groupCubicalNerve (Equiv.Perm (Fin 3))`.
5. **Erratum 5** (`\label{L:LemmaInvSymProp0}` (ii) / `\label{I:LemmaSymCompo}`, L1029): printing
   `Δ_j(x, y)` instead of `Δ_i(x, y)` leaves `Δ_i(x, y)` false on
   `FSG.obj (abelianCubicalNerve ℤ).toClassCubOmegaConnCat`.

## Main declarations

- `fsgBaseObj_quadCubeConnBase_isOmegaZero`
- `erratum1_singleSet_conn_assoc_independent`, `erratum1_fcgBaseObj_not_conn_conn_eq`
- `erratum2_lemmaInvConnProp0_wrong_index`
- `erratum3_rInv_sym_requires_ne`, `erratum3_rInv_invSym_requires_succ_ne`
- `erratum4_classCubOmegaCat_not_interchange_self`
- `erratum5_lemmaInvSymProp0_wrong_composable_index`

## Source correspondence

Countermodels for `arXiv:2401.10553v3` (L1029, L1113–1135, L1412, L1545–1546, L1688, L2253, L2281,
L2505, L2875–2895, L3804–3810).

## Formalization Notes

All items documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_10553

open CategoryTheory

/-! ### Erratum 1: Independence of 3-Connection Associativity (`SSS:DefCubSingleSetWithConn`) -/

/-- `fsgBaseObj quadCubeConnBase` satisfies the $(\omega, 0)$-groupoid condition `IsOmegaPCat 0`
in addition to every axiom of `SingleSetCubOmegaConnCatBase`. -/
lemma fsgBaseObj_quadCubeConnBase_isOmegaZero :
    (fsgBaseObj quadCubeConnBase).IsOmegaPCat 0 := by
  intro n _ i hi hin x _ _
  let B := quadCubeConnBase
  obtain ⟨m, hm, c, rfl⟩ := B.toClassCubOmegaCat.exists_rep_above x n
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨b, hb⟩ := quadCubeConnBase_isRiInv hi (by omega : i ≤ k + 1) c
  refine ⟨B.toClassCubOmegaCat.ι (k + 1) b, ?_⟩
  rcases hb with ⟨hab, hba, h1, h2⟩
  have h1' : (fsObj B.toClassCubOmegaCat).Composable i hi
      (B.toClassCubOmegaCat.ι (k + 1) c) (B.toClassCubOmegaCat.ι (k + 1) b) := by
    rw [fsObj_composable_iff, fsFace_ι B.toClassCubOmegaCat i hi (by omega) true c,
      fsFace_ι B.toClassCubOmegaCat i hi (by omega) false b, hab]
  have h2' : (fsObj B.toClassCubOmegaCat).Composable i hi
      (B.toClassCubOmegaCat.ι (k + 1) b) (B.toClassCubOmegaCat.ι (k + 1) c) := by
    rw [fsObj_composable_iff, fsFace_ι B.toClassCubOmegaCat i hi (by omega) true b,
      fsFace_ι B.toClassCubOmegaCat i hi (by omega) false c, hba]
  refine ⟨h1', h2', ?_, ?_⟩
  · change (fsObj B.toClassCubOmegaCat).comp i hi _ _ h1' =
      (fsObj B.toClassCubOmegaCat).face i hi false (B.toClassCubOmegaCat.ι (k + 1) c)
    rw [fsObj_comp_ι B.toClassCubOmegaCat i hi (by omega) hab h1', h1, fsObj_face,
      fsFace_ι B.toClassCubOmegaCat i hi (by omega) false c]
  · change (fsObj B.toClassCubOmegaCat).comp i hi _ _ h2' =
      (fsObj B.toClassCubOmegaCat).face i hi true (B.toClassCubOmegaCat.ι (k + 1) c)
    rw [fsObj_comp_ι B.toClassCubOmegaCat i hi (by omega) hba h2', h2, fsObj_face,
      fsFace_ι B.toClassCubOmegaCat i hi (by omega) true c]

/-- **Erratum 1 (single-set level)**: `fsgBaseObj quadCubeConnBase` satisfies every axiom listed in
`\label{SSS:DefCubSingleSetWithConn}` and `\label{SS:cubical-isabelle}` (together with
`IsOmegaPCat 0`) while violating the 3-connection associativity law `conn_assoc'`. -/
theorem erratum1_singleSet_conn_assoc_independent :
    ∃ (S : Type) (W : SingleSetCubOmegaConnCatBase.{0} S),
      W.IsOmegaPCat 0 ∧
      ∃ x : S, W.IsFixed 1 (le_refl 1) x ∧ W.IsFixed 2 (by omega) x ∧
        W.conn 1 (le_refl 1) true (W.conn 2 (by omega) true x) ≠
        W.conn 2 (by omega) true (W.sym 1 (le_refl 1) (W.conn 2 (by omega) true x)) := by
  obtain ⟨a₁, hna⟩ := quadCubeConnBase_not_conn_assoc
  let B := quadCubeConnBase
  let W := fsgBaseObj B
  let a₂ : B.Cell 2 := B.degen 1 (le_refl 1) (by omega) a₁
  let a : B.Cell 3 := B.degen 1 (le_refl 1) (by omega) a₂
  let x : fsCell B.toClassCubOmegaCat := B.ι 3 a
  have ha_deg2 : a = B.degen 2 (by omega) (by omega) a₂ :=
    B.degen_degen' (le_refl 1) (le_refl 1) (by omega) a₁
  have hx1 : W.IsFixed 1 (le_refl 1) x := by
    change (fsObj B.toClassCubOmegaCat).IsFixed 1 (le_refl 1) (B.ι 3 a)
    rw [fsIsFixed_iff_ι B.toClassCubOmegaCat 1 (le_refl 1) (by omega) a]
    exact congrArg (B.degen 1 (le_refl 1) (by omega))
      (B.face_degen_eq (le_refl 1) (by omega) false a₂)
  have hx2 : W.IsFixed 2 (by omega) x := by
    change (fsObj B.toClassCubOmegaCat).IsFixed 2 (by omega) (B.ι 3 a)
    rw [fsIsFixed_iff_ι B.toClassCubOmegaCat 2 (by omega) (by omega) a, ha_deg2]
    exact congrArg (B.degen 2 (by omega) (by omega))
      (B.face_degen_eq (n := 2) (by omega) (by omega) false a₂)
  let u : B.Cell 2 := B.conn 1 (le_refl 1) (le_refl 1) true a₁
  have hconn2 : W.conn 2 (by omega) true x = B.ι 3 (B.degen 1 (le_refl 1) (by omega) u) := by
    rw [fsgBaseObj_conn, fsgConn_ι B 2 (by omega) (by omega) true a, ha_deg2,
      B.face_degen_eq (n := 2) (by omega) (by omega) true a₂]
    exact congrArg (B.ι 3) (B.conn_degen_gt' (le_refl 1) (by omega) (by omega) true a₁)
  have hlhs : W.conn 1 (le_refl 1) true (W.conn 2 (by omega) true x) =
      B.ι 3 (B.conn 1 (le_refl 1) (by omega) true u) := by
    rw [hconn2, fsgBaseObj_conn, fsgConn_ι B 1 (le_refl 1) (by omega) true _,
      B.face_degen_eq (n := 2) (le_refl 1) (by omega) true u]
  have hsym : W.sym 1 (le_refl 1) (W.conn 2 (by omega) true x) =
      B.ι 3 (B.degen 2 (by omega) (by omega) u) := by
    rw [hconn2]
    change (fsObj B.toClassCubOmegaCat).sym 1 (le_refl 1)
        (B.ι 3 (B.degen 1 (le_refl 1) (by omega) u)) = _
    rw [fsObj_sym, fsSym_ι B.toClassCubOmegaCat 1 (le_refl 1) (by omega) _,
      B.face_degen_eq (n := 2) (le_refl 1) (by omega) false u]
  have hrhs : W.conn 2 (by omega) true (W.sym 1 (le_refl 1) (W.conn 2 (by omega) true x)) =
      B.ι 3 (B.conn 2 (by omega) (by omega) true u) := by
    rw [hsym, fsgBaseObj_conn, fsgConn_ι B 2 (by omega) (by omega) true _,
      B.face_degen_eq (n := 2) (by omega) (by omega) true u]
  refine ⟨fsCell B.toClassCubOmegaCat, W, fsgBaseObj_quadCubeConnBase_isOmegaZero,
    x, hx1, hx2, fun h ↦ hna ?_⟩
  rw [hlhs, hrhs] at h
  exact B.ι_injective 3 h

/-- **Erratum 1 (classical image level)**: without `conn_assoc'`, `fcgBaseObj` fails to produce a
`ClassCubOmegaConnCat` (`conn_conn_eq'` fails), refuting the unguarded
`\label{L:FCG-well-defined}`, and
`\label{T:EquivSinSetClassConnInv}` claims. -/
theorem erratum1_fcgBaseObj_not_conn_conn_eq :
    ∃ (S : Type) (W : SingleSetCubOmegaConnCatBase.{0} S),
      W.IsOmegaPCat 0 ∧
      ∃ (a : (fcgBaseObj W).Cell 1),
        (fcgBaseObj W).conn 1 (le_refl 1) (by omega) true
          ((fcgBaseObj W).conn 1 (le_refl 1) (le_refl 1) true a) ≠
        (fcgBaseObj W).conn 2 (by omega) (by omega) true
          ((fcgBaseObj W).conn 1 (le_refl 1) (le_refl 1) true a) := by
  obtain ⟨a₁, hna⟩ := quadCubeConnBase_not_conn_assoc
  let B := quadCubeConnBase
  let W := fsgBaseObj B
  let a₀ : B.Cell 1 := a₁
  let a : (fcgBaseObj W).Cell 1 := ⟨B.ι 1 a₀, fsObj_isFixedAbove_ι B.toClassCubOmegaCat 1 a₀⟩
  let u : B.Cell 2 := B.conn 1 (le_refl 1) (le_refl 1) true a₀
  have h1 : ((fcgBaseObj W).conn 1 (le_refl 1) (le_refl 1) true a).1 = B.ι 2 u := by
    rw [fcgBaseObj_conn_val, fsgBaseObj_conn]
    change fsgConn B 1 (le_refl 1) true
        ((fsObj B.toClassCubOmegaCat).invSymcomp 1 (le_refl 1) (1 + 1 - 1) (B.ι 1 a₀)) = _
    rw [fsObj_invSymcomp_ι (n := 1) (le_refl 1) (by omega) a₀,
      fsgConn_ι B 1 (le_refl 1) (le_refl 1) true _,
      B.face_degen_eq (n := 1) (le_refl 1) (by omega) true]
  have hlhs : ((fcgBaseObj W).conn 1 (le_refl 1) (by omega) true
      ((fcgBaseObj W).conn 1 (le_refl 1) (le_refl 1) true a)).1 =
      B.ι 3 (B.conn 1 (le_refl 1) (by omega) true u) := by
    rw [fcgBaseObj_conn_val, h1, fsgBaseObj_conn]
    change fsgConn B 1 (le_refl 1) true
        ((fsObj B.toClassCubOmegaCat).invSymcomp 1 (le_refl 1) (2 + 1 - 1) (B.ι 2 u)) = _
    rw [fsObj_invSymcomp_ι (n := 2) (le_refl 1) (by omega) u,
      fsgConn_ι B 1 (le_refl 1) (by omega) true _,
      B.face_degen_eq (n := 2) (le_refl 1) (by omega) true]
  have hrhs : ((fcgBaseObj W).conn 2 (by omega) (by omega) true
      ((fcgBaseObj W).conn 1 (le_refl 1) (le_refl 1) true a)).1 =
      B.ι 3 (B.conn 2 (by omega) (by omega) true u) := by
    rw [fcgBaseObj_conn_val, h1, fsgBaseObj_conn]
    change fsgConn B 2 (by omega) true
        ((fsObj B.toClassCubOmegaCat).invSymcomp 2 (by omega) (2 + 1 - 2) (B.ι 2 u)) = _
    rw [fsObj_invSymcomp_ι (n := 2) (by omega) (by omega) u,
      fsgConn_ι B 2 (by omega) (by omega) true _,
      B.face_degen_eq (n := 2) (by omega) (by omega) true]
  refine ⟨fsCell B.toClassCubOmegaCat, W, fsgBaseObj_quadCubeConnBase_isOmegaZero, a, fun h ↦ ?_⟩
  have hval := congrArg Subtype.val h
  rw [hlhs, hrhs] at hval
  exact hna (B.ι_injective 3 hval)

/-! ### Erratum 2: Wrong Subscript in `L:LemmaInvConnProp0` (i) (L1412) -/

/-- **Erratum 2**: `\label{L:LemmaInvConnProp0}` (i) assumes `x ∈ S^i` instead of `x ∈ S^j`. For
`i = 1, j = 2, α = true`, both equations fail on
`FSG.obj (abelianCubicalNerve ℤ).toClassCubOmegaConnCat`. -/
theorem erratum2_lemmaInvConnProp0_wrong_index :
    ∃ (S : Type) (C : SingleSetCubOmegaConnCat.{0} S) (x : S),
      C.IsFixed 1 (le_refl 1) x ∧
      C.face 2 (by omega) true (C.conn 2 (by omega) false x) ≠
        C.face 3 (by omega) true x ∧
      C.face 3 (by omega) true (C.conn 2 (by omega) false x) ≠
        C.face 3 (by omega) true x := by
  let N := abelianCubicalNerve ℤ
  let C := (FSG.obj N.toClassCubOmegaConnCat).str
  let a : NormCube ℤ 3 := ⟨fun v ↦ if v 1 && v 2 then 1 else 0, by simp⟩
  let x : (FSG.obj N.toClassCubOmegaConnCat).Carrier := N.ι 3 a
  have hfix1 : C.IsFixed 1 (le_refl 1) x := by
    change (fsObj N.toClassCubOmegaCat).IsFixed 1 (le_refl 1) (N.ι 3 a)
    rw [fsIsFixed_iff_ι N.toClassCubOmegaCat 1 (le_refl 1) (by omega) a]
    apply NormCube.ext; ext v
    change (NormCube.degen ℤ 1 (le_refl 1) (by omega)
      (NormCube.face ℤ 1 (le_refl 1) (by omega) false a)).val v = a.val v
    rw [NormCube.degen_val, NormCube.face_val]
    simp [a]
  have hf2 : N.face 2 (by omega) (by omega) false a = ⟨fun _ ↦ 0, rfl⟩ := by
    apply NormCube.ext; ext v
    change (NormCube.face ℤ 2 (by omega) (by omega) false a).val v = 0
    rw [NormCube.face_val]
    simp [a]
  have hconn2 : C.conn 2 (by omega) false x = N.ι 3 ⟨fun _ ↦ 0, rfl⟩ := by
    dsimp only [C]
    rw [FSG_obj_conn, fsgConn_ι N.toClassCubOmegaConnCatBase 2 (by omega) (by omega) false a]
    refine congrArg (N.ι 3) ?_
    change N.conn 2 (by omega) (by omega) false (N.face 2 (by omega) (by omega) false a) = _
    rw [hf2]
    apply NormCube.ext; ext v
    change (NormCube.conn ℤ 2 (by omega) (by omega) false ⟨fun _ ↦ 0, rfl⟩).val v = 0
    rw [NormCube.conn_val]
  have hzero_face (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
      C.face k hk1 true (N.ι 3 ⟨fun _ ↦ 0, rfl⟩) = N.ι 3 ⟨fun _ ↦ 0, rfl⟩ := by
    change (fsObj N.toClassCubOmegaCat).face k hk1 true (N.ι 3 ⟨fun _ ↦ 0, rfl⟩) = _
    rw [fsObj_face, fsFace_ι N.toClassCubOmegaCat k hk1 hk3 true ⟨fun _ ↦ 0, rfl⟩]
    refine congrArg (N.ι 3) ?_
    apply NormCube.ext; ext v
    change (NormCube.degen ℤ k hk1 hk3
      (NormCube.face ℤ k hk1 hk3 true ⟨fun _ ↦ 0, rfl⟩)).val v = 0
    rw [NormCube.degen_val, NormCube.face_val]; simp
  refine ⟨(FSG.obj N.toClassCubOmegaConnCat).Carrier, C, x, hfix1, ?_, ?_⟩
  · intro heq
    rw [hconn2, hzero_face 2 (by omega) (by omega)] at heq
    change _ = (fsObj N.toClassCubOmegaCat).face 3 (by omega) true (N.ι 3 a) at heq
    rw [fsObj_face, fsFace_ι N.toClassCubOmegaCat 3 (by omega) (le_refl 3) true a] at heq
    have hcell := N.ι_injective 3 heq
    have hval := congrFun (congrArg NormCube.val hcell) (fun k : Fin 3 ↦ k.1 == 1)
    change 0 = (NormCube.degen ℤ 3 (by omega) (le_refl 3)
      (NormCube.face ℤ 3 (by omega) (le_refl 3) true a)).val (fun k : Fin 3 ↦ k.1 == 1) at hval
    rw [NormCube.degen_val, NormCube.face_val] at hval
    simp [a] at hval
  · intro heq
    rw [hconn2, hzero_face 3 (by omega) (le_refl 3)] at heq
    change _ = (fsObj N.toClassCubOmegaCat).face 3 (by omega) true (N.ι 3 a) at heq
    rw [fsObj_face, fsFace_ι N.toClassCubOmegaCat 3 (by omega) (le_refl 3) true a] at heq
    have hcell := N.ι_injective 3 heq
    have hval := congrFun (congrArg NormCube.val hcell) (fun k : Fin 3 ↦ k.1 == 1)
    change 0 = (NormCube.degen ℤ 3 (by omega) (le_refl 3)
      (NormCube.face ℤ 3 (by omega) (le_refl 3) true a)).val (fun k : Fin 3 ↦ k.1 == 1) at hval
    rw [NormCube.degen_val, NormCube.face_val] at hval
    simp [a] at hval

/-! ### Erratum 3: Missing Non-Equality Hypotheses in `I:PropRiCompatFace` (iii)–(iv) (L1545–1546)
-/

/-- **Erratum 3 (item (iii))**: `\label{I:PropRiCompatFace}` (iii) omits `j ≠ i` in
`r_i (s_j y) = s_j (r_i y)`. For `i = j = 2`, `(FSGInv 0).obj (abelianCubicalNerve ℤ)` refutes the
equality on a cell `y ∈ S^2`. -/
theorem erratum3_rInv_sym_requires_ne :
    ∃ (S : Type) (C : SingleSetCubOmegaInvCat.{0} 0 S) (y : S),
      C.IsFixed 2 (by omega) y ∧ C.IsRiInv 2 (by omega) y ∧
      C.rInv 2 (by omega) (C.sym 2 (by omega) y) ≠
        C.sym 2 (by omega) (C.rInv 2 (by omega) y) := by
  let N := abelianCubicalNerve ℤ
  let C := ((FSGInv 0).obj N).str
  let a : NormCube ℤ 3 := ⟨fun v ↦ if v 2 then 1 else 0, by simp⟩
  let y : ((FSGInv 0).obj N).Carrier := N.ι 3 a
  have hfix2 : C.IsFixed 2 (by omega) y := by
    change (fsObj N.toClassCubOmegaCat).IsFixed 2 (by omega) (N.ι 3 a)
    rw [fsIsFixed_iff_ι N.toClassCubOmegaCat 2 (by omega) (by omega) a]
    apply NormCube.ext; ext v
    change (NormCube.degen ℤ 2 (by omega) (by omega)
      (NormCube.face ℤ 2 (by omega) (by omega) false a)).val v = a.val v
    rw [NormCube.degen_val, NormCube.face_val]; simp [a]
  have hy_inv : C.IsRiInv 2 (by omega) y := C.isRiInv_of_isFixed (by omega) hfix2
  have hrinv_y : C.rInv 2 (by omega) y = y := C.rInv_of_isFixed (by omega) hfix2
  let b : NormCube ℤ 3 := N.degen 3 (by omega) (le_refl 3) (N.face 2 (by omega) (by omega) false a)
  have hsym_y : C.sym 2 (by omega) y = N.ι 3 b := by
    change fsSym N.toClassCubOmegaCat 2 (by omega) (N.ι 3 a) = N.ι 3 b
    exact fsSym_ι N.toClassCubOmegaCat 2 (by omega) (by omega) a
  have hpair_b : C.IsRiInvPair 2 (by omega) (N.ι 3 b) (N.ι 3 (NormCube.inv ℤ 2 (by omega)
      (by omega) b)) :=
    fsgObj_isRiInvPair_of_class N.toClassCubOmegaConnCat (by omega) (by omega)
      (abelianCubicalNerve_isRiInvPair ℤ (by omega) (by omega) b)
  have hrinv_sym : C.rInv 2 (by omega) (C.sym 2 (by omega) y) =
      N.ι 3 (NormCube.inv ℤ 2 (by omega) (by omega) b) := by
    rw [hsym_y]
    exact C.toSingleSetCubOmegaConnCatBase.rInv_eq_of_isRiInvPair (by omega) hpair_b
  refine ⟨((FSGInv 0).obj N).Carrier, C, y, hfix2, hy_inv, fun heq ↦ ?_⟩
  rw [hrinv_sym, hrinv_y, hsym_y] at heq
  have hcell := N.ι_injective 3 heq
  have hval := congrFun (congrArg NormCube.val hcell) (fun k : Fin 3 ↦ k.1 == 1)
  change (NormCube.inv ℤ 2 (by omega) (by omega) b).val (fun k : Fin 3 ↦ k.1 == 1) =
    b.val (fun k : Fin 3 ↦ k.1 == 1) at hval
  have hb_eval (w : Fin 3 → Bool) : b.val w = if w 1 then 1 else 0 := by
    change (NormCube.degen ℤ 3 (by omega) (le_refl 3)
      (NormCube.face ℤ 2 (by omega) (by omega) false a)).val w = _
    rw [NormCube.degen_val, NormCube.face_val]
    simp [a]
  rw [NormCube.inv_val, hb_eval, hb_eval, hb_eval] at hval
  simp at hval

/-- **Erratum 3 (item (iv))**: `\label{I:PropRiCompatFace}` (iv) omits `j + 1 ≠ i` in
`r_i (\tilde{s}_j y) = \tilde{s}_j (r_i y)`. For `i = 2, j = 1`,
`(FSGInv 0).obj (abelianCubicalNerve ℤ)` refutes the equality on a cell `y ∈ S^2`. -/
theorem erratum3_rInv_invSym_requires_succ_ne :
    ∃ (S : Type) (C : SingleSetCubOmegaInvCat.{0} 0 S) (y : S),
      C.IsFixed 2 (by omega) y ∧ C.IsRiInv 2 (by omega) y ∧
      C.rInv 2 (by omega) (C.invSym 1 (le_refl 1) y) ≠
        C.invSym 1 (le_refl 1) (C.rInv 2 (by omega) y) := by
  let N := abelianCubicalNerve ℤ
  let C := ((FSGInv 0).obj N).str
  let a : NormCube ℤ 2 := ⟨fun v ↦ if v 0 then 1 else 0, by simp⟩
  let y : ((FSGInv 0).obj N).Carrier := N.ι 2 a
  have hfix2 : C.IsFixed 2 (by omega) y := by
    change (fsObj N.toClassCubOmegaCat).IsFixed 2 (by omega) (N.ι 2 a)
    rw [fsIsFixed_iff_ι N.toClassCubOmegaCat 2 (by omega) (le_refl 2) a]
    apply NormCube.ext; ext v
    change (NormCube.degen ℤ 2 (by omega) (le_refl 2)
      (NormCube.face ℤ 2 (by omega) (le_refl 2) false a)).val v = a.val v
    rw [NormCube.degen_val, NormCube.face_val]; simp [a]
  have hy_inv : C.IsRiInv 2 (by omega) y := C.isRiInv_of_isFixed (by omega) hfix2
  have hrinv_y : C.rInv 2 (by omega) y = y := C.rInv_of_isFixed (by omega) hfix2
  let b : NormCube ℤ 2 := N.degen 1 (le_refl 1) (by omega) (N.face 2 (by omega) (le_refl 2) false a)
  have hinvSym_y : C.invSym 1 (le_refl 1) y = N.ι 2 b := by
    change fsInvSym N.toClassCubOmegaCat 1 (le_refl 1) (N.ι 2 a) = N.ι 2 b
    exact fsInvSym_ι N.toClassCubOmegaCat 1 (le_refl 1) (le_refl 2) a
  have hpair_b : C.IsRiInvPair 2 (by omega) (N.ι 2 b) (N.ι 2 (NormCube.inv ℤ 2 (by omega)
      (le_refl 2) b)) :=
    fsgObj_isRiInvPair_of_class N.toClassCubOmegaConnCat (by omega) (le_refl 2)
      (abelianCubicalNerve_isRiInvPair ℤ (by omega) (le_refl 2) b)
  have hrinv_invSym : C.rInv 2 (by omega) (C.invSym 1 (le_refl 1) y) =
      N.ι 2 (NormCube.inv ℤ 2 (by omega) (le_refl 2) b) := by
    rw [hinvSym_y]
    exact C.toSingleSetCubOmegaConnCatBase.rInv_eq_of_isRiInvPair (by omega) hpair_b
  refine ⟨((FSGInv 0).obj N).Carrier, C, y, hfix2, hy_inv, fun heq ↦ ?_⟩
  rw [hrinv_invSym, hrinv_y, hinvSym_y] at heq
  have hcell := N.ι_injective 2 heq
  have hval := congrFun (congrArg NormCube.val hcell) (fun k : Fin 2 ↦ k.1 == 1)
  change (NormCube.inv ℤ 2 (by omega) (le_refl 2) b).val (fun k : Fin 2 ↦ k.1 == 1) =
    b.val (fun k : Fin 2 ↦ k.1 == 1) at hval
  have hb_eval (w : Fin 2 → Bool) : b.val w = if w 1 then 1 else 0 := by
    change (NormCube.degen ℤ 1 (le_refl 1) (by omega)
      (NormCube.face ℤ 2 (by omega) (le_refl 2) false a)).val w = _
    rw [NormCube.degen_val, NormCube.face_val]; simp [a]
  rw [NormCube.inv_val, hb_eval, hb_eval, hb_eval] at hval
  simp at hval

/-! ### Erratum 4: Missing `i ≠ j` in `SSS:DefClassCubCat` (v) (L1688) -/

/-- **Erratum 4**: `\label{SSS:DefClassCubCat}` (v) states the interchange law for all
`1 ≤ i, j ≤ n` without `i ≠ j`. `groupCubicalNerve (Equiv.Perm (Fin 3))` satisfies every
classical cubical $\omega$-category axiom while failing the `i = j = 1` interchange equation. -/
theorem erratum4_classCubOmegaCat_not_interchange_self :
    ∃ (C : ClassCubOmegaCat.{0}) (a b c d : C.Cell 1)
      (hab : C.face 1 (le_refl 1) (le_refl 1) true a =
        C.face 1 (le_refl 1) (le_refl 1) false b)
      (hcd : C.face 1 (le_refl 1) (le_refl 1) true c =
        C.face 1 (le_refl 1) (le_refl 1) false d)
      (hac : C.face 1 (le_refl 1) (le_refl 1) true a =
        C.face 1 (le_refl 1) (le_refl 1) false c)
      (hbd : C.face 1 (le_refl 1) (le_refl 1) true b =
        C.face 1 (le_refl 1) (le_refl 1) false d)
      (hL : C.face 1 (le_refl 1) (le_refl 1) true (C.comp 1 (le_refl 1) (le_refl 1) a b hab) =
        C.face 1 (le_refl 1) (le_refl 1) false (C.comp 1 (le_refl 1) (le_refl 1) c d hcd))
      (hR : C.face 1 (le_refl 1) (le_refl 1) true (C.comp 1 (le_refl 1) (le_refl 1) a c hac) =
        C.face 1 (le_refl 1) (le_refl 1) false (C.comp 1 (le_refl 1) (le_refl 1) b d hbd)),
      C.comp 1 (le_refl 1) (le_refl 1)
        (C.comp 1 (le_refl 1) (le_refl 1) a b hab)
        (C.comp 1 (le_refl 1) (le_refl 1) c d hcd) hL ≠
      C.comp 1 (le_refl 1) (le_refl 1)
        (C.comp 1 (le_refl 1) (le_refl 1) a c hac)
        (C.comp 1 (le_refl 1) (le_refl 1) b d hbd) hR :=
  ⟨groupCubicalNerve (Equiv.Perm (Fin 3)),
    groupCubicalNerve_not_interchange_self (G := Equiv.Perm (Fin 3))
      (x := Equiv.swap 0 1) (y := Equiv.swap 1 2) (by decide)⟩

/-! ### Erratum 5: Wrong Composability Index in `L:LemmaInvSymProp0` (ii) (L1029) -/

/-- **Erratum 5**: `\label{L:LemmaInvSymProp0}` (ii) (`\label{I:LemmaSymCompo}`, L1029) prints
`Δ_j(x, y)` instead of `Δ_i(x, y)` in `s_i (x ∘_i y) = s_i x ∘_{i+1} s_i y`. For `i = 2, j = 1`,
`FSG.obj (abelianCubicalNerve ℤ).toClassCubOmegaConnCat` has `x, y ∈ S^2` satisfying `Δ_1(x, y)`
for which `Δ_2(x, y)` (domain of `x ∘_2 y`) fails. -/
theorem erratum5_lemmaInvSymProp0_wrong_composable_index :
    ∃ (S : Type) (C : SingleSetCubOmegaCat.{0} S) (x y : S),
      C.IsFixed 2 (by omega) x ∧ C.IsFixed 2 (by omega) y ∧
      C.Composable 1 (le_refl 1) x y ∧ ¬ C.Composable 2 (by omega) x y := by
  let N := abelianCubicalNerve ℤ
  let C := (FSG.obj N.toClassCubOmegaConnCat).str.toSingleSetCubOmegaCat
  let a : NormCube ℤ 1 := ⟨fun _ ↦ 0, rfl⟩
  let b : NormCube ℤ 1 := ⟨fun v ↦ if v 0 then 1 else 0, by simp⟩
  let x : (FSG.obj N.toClassCubOmegaConnCat).Carrier := N.ι 1 a
  let y : (FSG.obj N.toClassCubOmegaConnCat).Carrier := N.ι 1 b
  have hfix_x : C.IsFixed 2 (by omega) x :=
    fsObj_isFixedAbove_ι N.toClassCubOmegaCat 1 a 2 (by omega) (by omega)
  have hfix_y : C.IsFixed 2 (by omega) y :=
    fsObj_isFixedAbove_ι N.toClassCubOmegaCat 1 b 2 (by omega) (by omega)
  have hface_a : N.face 1 (le_refl 1) (le_refl 1) true a =
      N.face 1 (le_refl 1) (le_refl 1) false b := by
    apply NormCube.ext; ext v
    change (NormCube.face ℤ 1 (le_refl 1) (le_refl 1) true a).val v =
      (NormCube.face ℤ 1 (le_refl 1) (le_refl 1) false b).val v
    rw [NormCube.face_val, NormCube.face_val]
    simp [a, b]
  have hcomp1 : C.Composable 1 (le_refl 1) x y := by
    change (fsObj N.toClassCubOmegaCat).Composable 1 (le_refl 1) (N.ι 1 a) (N.ι 1 b)
    rw [fsObj_composable_iff, fsFace_ι N.toClassCubOmegaCat 1 (le_refl 1) (le_refl 1) true a,
      fsFace_ι N.toClassCubOmegaCat 1 (le_refl 1) (le_refl 1) false b, hface_a]
  refine ⟨(FSG.obj N.toClassCubOmegaConnCat).Carrier, C, x, y, hfix_x, hfix_y, hcomp1,
    fun hcomp2 ↦ ?_⟩
  rw [C.composable_iff, (C.isFixed_iff_face 2 (by omega) true x).mp hfix_x,
    (C.isFixed_iff_face 2 (by omega) false y).mp hfix_y] at hcomp2
  have hcell := N.ι_injective 1 hcomp2
  have hval := congrFun (congrArg NormCube.val hcell) (fun _ ↦ true)
  simp [a, b] at hval

end Papers.arxiv_2401_10553

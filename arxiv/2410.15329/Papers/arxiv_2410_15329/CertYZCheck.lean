module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Y. He, Mark Holmes, "All In: Give me
   your money!", arXiv:2410.15329, https://arxiv.org/abs/2410.15329. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15329.CertYZDefs

/-!
# Branch-and-Bound Certificate Verification for `certDiff4YZ`

Verifies `certDiff4YZ` against `polyDiff4YZVal` on `coneAtomsYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

private lemma certDiff4YZ_sub1 :
    bndCertCheckYZ (-28)
      (      (LinAtom.pos ⟨(-3), 1, 0⟩) :: (LinAtom.pos ⟨(-2), 1, 0⟩) ::
        (LinAtom.pos ⟨1, 1, (-1)⟩) :: coneAtomsYZ)
      (yz_n20) = true := by
  rw [yz_n20_def]; refine bndCertCheckYZ_branch ?_ ?_
  · decide
  · rw [yz_n19_def]; refine bndCertCheckYZ_branch ?_ ?_
    · rw [yz_n16_def]; refine bndCertCheckYZ_branch ?_ ?_
      · rw [yz_n15_def]; refine bndCertCheckYZ_branch ?_ ?_
        · rw [yz_n13_def]; refine bndCertCheckYZ_branch ?_ ?_
          · decide
          · decide
        · rw [yz_n14_def]; refine bndCertCheckYZ_branch ?_ ?_
          · decide
          · decide
      · decide
    · rw [yz_n18_def]; refine bndCertCheckYZ_branch ?_ ?_
      · rw [yz_n17_def]; refine bndCertCheckYZ_branch ?_ ?_
        · decide
        · decide
      · decide

private lemma certDiff4YZ_sub2 :
    bndCertCheckYZ (-28)
      (      ((LinAtom.pos ⟨(-3), 1, 0⟩)).negate :: (LinAtom.pos ⟨(-2), 1, 0⟩) ::
        (LinAtom.pos ⟨1, 1, (-1)⟩) ::
        coneAtomsYZ)
      (yz_n25) = true := by
  rw [yz_n25_def]; refine bndCertCheckYZ_branch ?_ ?_
  · rw [yz_n24_def]; refine bndCertCheckYZ_branch ?_ ?_
    · decide
    · rw [yz_n23_def]; refine bndCertCheckYZ_branch ?_ ?_
      · rw [yz_n22_def]; refine bndCertCheckYZ_branch ?_ ?_
        · rw [yz_n21_def]; refine bndCertCheckYZ_branch ?_ ?_
          · decide
          · decide
        · decide
      · decide
  · decide

private lemma certDiff4YZ_sub3 :
    bndCertCheckYZ (-28)
      (      (LinAtom.pos ⟨(-2), 0, 1⟩) :: ((LinAtom.pos ⟨(-2), 1, 0⟩)).negate ::
        (LinAtom.pos ⟨1, 1, (-1)⟩) ::
        coneAtomsYZ)
      (yz_n32) = true := by
  rw [yz_n32_def]; refine bndCertCheckYZ_branch ?_ ?_
  · rw [yz_n31_def]; refine bndCertCheckYZ_branch ?_ ?_
    · rw [yz_n30_def]; refine bndCertCheckYZ_branch ?_ ?_
      · rw [yz_n29_def]; refine bndCertCheckYZ_branch ?_ ?_
        · rw [yz_n28_def]; refine bndCertCheckYZ_branch ?_ ?_
          · rw [yz_n27_def]; refine bndCertCheckYZ_branch ?_ ?_
            · decide
            · decide
          · decide
        · decide
      · decide
    · decide
  · decide

private lemma certDiff4YZ_sub4 :
    bndCertCheckYZ (-28)
      (      (LinAtom.pos ⟨(-3), 1, 1⟩) :: (LinAtom.pos ⟨2, 0, (-1)⟩) ::
        ((LinAtom.pos ⟨(-2), 0, 1⟩)).negate ::
        ((LinAtom.pos ⟨(-2), 1, 0⟩)).negate :: (LinAtom.pos ⟨1, 1, (-1)⟩) :: coneAtomsYZ)
      (yz_n37) = true := by
  rw [yz_n37_def]; refine bndCertCheckYZ_branch ?_ ?_
  · rw [yz_n36_def]; refine bndCertCheckYZ_branch ?_ ?_
    · rw [yz_n33_def]; refine bndCertCheckYZ_branch ?_ ?_
      · decide
      · decide
    · rw [yz_n35_def]; refine bndCertCheckYZ_branch ?_ ?_
      · decide
      · rw [yz_n34_def]; refine bndCertCheckYZ_branch ?_ ?_
        · decide
        · decide
  · decide

private lemma certDiff4YZ_sub5 :
    bndCertCheckYZ (-28)
      (      ((LinAtom.pos ⟨(-3), 1, 1⟩)).negate :: (LinAtom.pos ⟨2, 0, (-1)⟩) ::
        ((LinAtom.pos ⟨(-2), 0, 1⟩)).negate ::
        ((LinAtom.pos ⟨(-2), 1, 0⟩)).negate :: (LinAtom.pos ⟨1, 1, (-1)⟩) :: coneAtomsYZ)
      (yz_n45) = true := by
  rw [yz_n45_def]; refine bndCertCheckYZ_branch ?_ ?_
  · rw [yz_n43_def]; refine bndCertCheckYZ_branch ?_ ?_
    · rw [yz_n42_def]; refine bndCertCheckYZ_branch ?_ ?_
      · rw [yz_n39_def]; refine bndCertCheckYZ_branch ?_ ?_
        · decide
        · rw [yz_n38_def]; refine bndCertCheckYZ_branch ?_ ?_
          · decide
          · decide
      · rw [yz_n41_def]; refine bndCertCheckYZ_branch ?_ ?_
        · rw [yz_n40_def]; refine bndCertCheckYZ_branch ?_ ?_
          · decide
          · decide
        · decide
    · decide
  · rw [yz_n44_def]; refine bndCertCheckYZ_branch ?_ ?_
    · decide
    · decide

private lemma certDiff4YZ_sub6 :
    bndCertCheckYZ (-28)
      (      ((LinAtom.pos ⟨2, 0, (-1)⟩)).negate :: ((LinAtom.pos ⟨(-2), 0, 1⟩)).negate ::
        ((LinAtom.pos ⟨(-2), 1, 0⟩)).negate :: (LinAtom.pos ⟨1, 1, (-1)⟩) :: coneAtomsYZ)
      (yz_n49) = true := by
  rw [yz_n49_def]; refine bndCertCheckYZ_branch ?_ ?_
  · rw [yz_n48_def]; refine bndCertCheckYZ_branch ?_ ?_
    · rw [yz_n47_def]; refine bndCertCheckYZ_branch ?_ ?_
      · decide
      · decide
    · decide
  · decide

private lemma certDiff4YZ_sub7 :
    bndCertCheckYZ (-28)
      (      (LinAtom.nonneg ⟨1, (-5), 3⟩) :: (LinAtom.pos ⟨0, 5, (-3)⟩) ::
        (LinAtom.pos ⟨3, 1, (-1)⟩) ::
        (LinAtom.pos ⟨(-3), 1, 0⟩) :: (LinAtom.pos ⟨0, 3, (-1)⟩) :: (LinAtom.pos ⟨(-2), 1, 0⟩) ::
        (LinAtom.pos ⟨(-3), 0, 1⟩) :: (LinAtom.pos ⟨(-1), (-1), 1⟩) ::
        ((LinAtom.pos ⟨1, 1, (-1)⟩)).negate ::
        coneAtomsYZ)
      ((.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk84, yz_fk409, yz_fk48, yz_fk741
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk84, yz_fk409, yz_fk48, yz_fk517
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk742, yz_fk40, yz_fk49, yz_fk517
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk742, yz_fk40, yz_fk49, yz_fk517
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk743, yz_fk37, yz_fk49, yz_fk744
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk745
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk746
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk747, yz_fk748
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk750
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk2, yz_fk751, yz_fk752
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk754
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk755],
        yz_eP 0 [yz_fk756], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757],
        yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk758],
        yz_eN (-1), yz_eP 0 [yz_fk759], yz_eN (-1), yz_eP 0 [yz_fk760],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk762], yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk760], yz_eN (-1),
        yz_eP 0 [yz_fk765], yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk758],
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk762], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk766], yz_eN (-1),
        yz_eP 0 [yz_fk767], yz_eP 0 [yz_fk768], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eN (-1), yz_eP 0 [yz_fk769], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk305], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk770], yz_eP 0 [yz_fk769], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk771], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk773], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk774],
        yz_eP 0 [yz_fk774], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk775], yz_eP 0 [yz_fk776], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk769], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk777], yz_eP 0 [yz_fk778], yz_eP 0 [yz_fk779],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk780], yz_eP 0 [yz_fk769],
        yz_eP 0 [yz_fk62], yz_eN (-1), yz_eP 0 [yz_fk781]])) = true := by
  decide

private lemma certDiff4YZ_sub8 :
    bndCertCheckYZ (-28)
      (      (LinAtom.nonneg ⟨5, (-3), 1⟩) :: ((LinAtom.nonneg ⟨1, (-5), 3⟩)).negate ::
        (LinAtom.pos ⟨0, 5, (-3)⟩) ::
        (LinAtom.pos ⟨3, 1, (-1)⟩) :: (LinAtom.pos ⟨(-3), 1, 0⟩) :: (LinAtom.pos ⟨0, 3, (-1)⟩) ::
        (LinAtom.pos ⟨(-2), 1, 0⟩) :: (LinAtom.pos ⟨(-3), 0, 1⟩) :: (LinAtom.pos ⟨(-1), (-1), 1⟩) ::
        ((LinAtom.pos ⟨1, 1, (-1)⟩)).negate :: coneAtomsYZ)
      ((.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk84, yz_fk409, yz_fk48, yz_fk782
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk144, yz_fk1, yz_fk58, yz_fk783
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk743, yz_fk37, yz_fk49, yz_fk784
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk743, yz_fk37, yz_fk49, yz_fk315
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk315
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk785
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk786
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk787
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk788, yz_fk789
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk788, yz_fk790
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk791
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk793, yz_fk794
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk315
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk785
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk2, yz_fk795, yz_fk796
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk754
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk797],
        yz_eP 0 [yz_fk756], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757],
        yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk384], yz_eP 0 [yz_fk758],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk760],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763],
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk760], yz_eN (-1), yz_eP 0 [yz_fk765],
        yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk174],
        yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk798], yz_eP 0 [yz_fk798],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk766], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764], yz_eN (-1),
        yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk799], yz_eP 0 [yz_fk799],
        yz_eP 0 [yz_fk800], yz_eP 0 [yz_fk305], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk801], yz_eP 0 [yz_fk769], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk802], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk803], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk774],
        yz_eP 0 [yz_fk774], yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk775], yz_eP 0 [yz_fk776], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk804],
        yz_eP 0 [yz_fk804], yz_eP 0 [yz_fk805], yz_eP 0 [yz_fk778],
        yz_eP 0 [yz_fk806], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk807],
        yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk62], yz_eN (-1),
        yz_eP 0 [yz_fk808]])) = true := by
  decide

private lemma certDiff4YZ_sub9 :
    bndCertCheckYZ (-28)
      (      (LinAtom.pos ⟨7, (-1), 0⟩) :: ((LinAtom.nonneg ⟨5, (-3), 1⟩)).negate ::
        ((LinAtom.nonneg ⟨1, (-5), 3⟩)).negate :: (LinAtom.pos ⟨0, 5, (-3)⟩) ::
        (LinAtom.pos ⟨3, 1, (-1)⟩) ::
        (LinAtom.pos ⟨(-3), 1, 0⟩) :: (LinAtom.pos ⟨0, 3, (-1)⟩) :: (LinAtom.pos ⟨(-2), 1, 0⟩) ::
        (LinAtom.pos ⟨(-3), 0, 1⟩) :: (LinAtom.pos ⟨(-1), (-1), 1⟩) ::
        ((LinAtom.pos ⟨1, 1, (-1)⟩)).negate ::
        coneAtomsYZ)
      (yz_n63) = true := by
  rw [yz_n63_def]; refine bndCertCheckYZ_branch ?_ ?_
  · rw [yz_n57_def]; refine bndCertCheckYZ_branch ?_ ?_
    · decide
    · rw [yz_n56_def]; refine bndCertCheckYZ_branch ?_ ?_
      · rw [yz_n55_def]; refine bndCertCheckYZ_branch ?_ ?_
        · rw [yz_n53_def]; refine bndCertCheckYZ_branch ?_ ?_
          · decide
          · decide
        · rw [yz_n54_def]; refine bndCertCheckYZ_branch ?_ ?_
          · decide
          · decide
      · decide
  · rw [yz_n62_def]; refine bndCertCheckYZ_branch ?_ ?_
    · rw [yz_n59_def]; refine bndCertCheckYZ_branch ?_ ?_
      · rw [yz_n58_def]; refine bndCertCheckYZ_branch ?_ ?_
        · decide
        · decide
      · decide
    · rw [yz_n61_def]; refine bndCertCheckYZ_branch ?_ ?_
      · rw [yz_n60_def]; refine bndCertCheckYZ_branch ?_ ?_
        · decide
        · decide
      · decide

private lemma certDiff4YZ_sub10 :
    bndCertCheckYZ (-28)
      (      ((LinAtom.pos ⟨7, (-1), 0⟩)).negate :: ((LinAtom.nonneg ⟨5, (-3), 1⟩)).negate ::
        ((LinAtom.nonneg ⟨1, (-5), 3⟩)).negate :: (LinAtom.pos ⟨0, 5, (-3)⟩) ::
        (LinAtom.pos ⟨3, 1, (-1)⟩) ::
        (LinAtom.pos ⟨(-3), 1, 0⟩) :: (LinAtom.pos ⟨0, 3, (-1)⟩) :: (LinAtom.pos ⟨(-2), 1, 0⟩) ::
        (LinAtom.pos ⟨(-3), 0, 1⟩) :: (LinAtom.pos ⟨(-1), (-1), 1⟩) ::
        ((LinAtom.pos ⟨1, 1, (-1)⟩)).negate ::
        coneAtomsYZ)
      (yz_n71) = true := by
  rw [yz_n71_def]; refine bndCertCheckYZ_branch ?_ ?_
  · rw [yz_n69_def]; refine bndCertCheckYZ_branch ?_ ?_
    · rw [yz_n68_def]; refine bndCertCheckYZ_branch ?_ ?_
      · rw [yz_n65_def]; refine bndCertCheckYZ_branch ?_ ?_
        · rw [yz_n64_def]; refine bndCertCheckYZ_branch ?_ ?_
          · decide
          · decide
        · decide
      · rw [yz_n67_def]; refine bndCertCheckYZ_branch ?_ ?_
        · rw [yz_n66_def]; refine bndCertCheckYZ_branch ?_ ?_
          · decide
          · decide
        · decide
    · decide
  · rw [yz_n70_def]; refine bndCertCheckYZ_branch ?_ ?_
    · decide
    · decide

private lemma certDiff4YZ_sub11 :
    bndCertCheckYZ (-28)
      (      ((LinAtom.pos ⟨0, 5, (-3)⟩)).negate :: (LinAtom.pos ⟨3, 1, (-1)⟩) ::
        (LinAtom.pos ⟨(-3), 1, 0⟩) ::
        (LinAtom.pos ⟨0, 3, (-1)⟩) :: (LinAtom.pos ⟨(-2), 1, 0⟩) :: (LinAtom.pos ⟨(-3), 0, 1⟩) ::
        (LinAtom.pos ⟨(-1), (-1), 1⟩) :: ((LinAtom.pos ⟨1, 1, (-1)⟩)).negate :: coneAtomsYZ)
      ((.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk742, yz_fk40, yz_fk49, yz_fk440
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk742, yz_fk40, yz_fk49, yz_fk440
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk743, yz_fk37, yz_fk49, yz_fk922
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk923
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk924
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk47, yz_fk925, yz_fk926
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk927
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk2, yz_fk928, yz_fk929
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk930, yz_fk199, yz_fk931
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk754
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk753, yz_fk300, yz_fk58, yz_fk12
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk84],
        yz_eP 0 [yz_fk84], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk758], yz_eN (-1),
        yz_eP 0 [yz_fk932], yz_eP 0 [yz_fk463], yz_eP 0 [yz_fk760],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eN (-1),
        yz_eP 0 [yz_fk933], yz_eN (-1), yz_eP 0 [yz_fk934],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk463],
        yz_eP 0 [yz_fk760], yz_eP 0 [yz_fk935], yz_eP 0 [yz_fk935],
        yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk758], yz_eP 0 [yz_fk174],
        yz_eP 0 [yz_fk174], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eN (-1), yz_eP 0 [yz_fk933], yz_eN (-1), yz_eP 0 [yz_fk934],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk766], yz_eP 0 [yz_fk936], yz_eP 0 [yz_fk937],
        yz_eP 0 [yz_fk938], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eP 0 [yz_fk769], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk939], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk940],
        yz_eP 0 [yz_fk769], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk941],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk942],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk774], yz_eP 0 [yz_fk774],
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk775],
        yz_eP 0 [yz_fk776], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk769], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk943],
        yz_eP 0 [yz_fk778], yz_eP 0 [yz_fk944], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk945], yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk62],
        yz_eN (-1), yz_eP 0 [yz_fk946]])) = true := by
  decide

private lemma certDiff4YZ_sub12 :
    bndCertCheckYZ (-28)
      (      (LinAtom.nonneg ⟨5, 1, (-1)⟩) :: (LinAtom.pos ⟨(-3), (-1), 1⟩) ::
        (LinAtom.pos ⟨(-1), 3, (-1)⟩) ::
        ((LinAtom.pos ⟨3, 1, (-1)⟩)).negate :: (LinAtom.pos ⟨(-3), 1, 0⟩) ::
        (LinAtom.pos ⟨0, 3, (-1)⟩) ::
        (LinAtom.pos ⟨(-2), 1, 0⟩) :: (LinAtom.pos ⟨(-3), 0, 1⟩) :: (LinAtom.pos ⟨(-1), (-1), 1⟩) ::
        ((LinAtom.pos ⟨1, 1, (-1)⟩)).negate :: coneAtomsYZ)
      (yz_n84) = true := by
  rw [yz_n84_def]; refine bndCertCheckYZ_branch ?_ ?_
  · rw [yz_n77_def]; refine bndCertCheckYZ_branch ?_ ?_
    · decide
    · rw [yz_n76_def]; refine bndCertCheckYZ_branch ?_ ?_
      · decide
      · decide
  · rw [yz_n83_def]; refine bndCertCheckYZ_branch ?_ ?_
    · rw [yz_n82_def]; refine bndCertCheckYZ_branch ?_ ?_
      · decide
      · rw [yz_n81_def]; refine bndCertCheckYZ_branch ?_ ?_
        · rw [yz_n80_def]; refine bndCertCheckYZ_branch ?_ ?_
          · decide
          · rw [yz_n79_def]; refine bndCertCheckYZ_branch ?_ ?_
            · rw [yz_n78_def]; refine bndCertCheckYZ_branch ?_ ?_
              · decide
              · decide
            · decide
        · decide
    · decide

private lemma certDiff4YZ_sub13 :
    bndCertCheckYZ (-28)
      (      ((LinAtom.nonneg ⟨5, 1, (-1)⟩)).negate :: (LinAtom.pos ⟨(-3), (-1), 1⟩) ::
        (LinAtom.pos ⟨(-1), 3, (-1)⟩) ::
        ((LinAtom.pos ⟨3, 1, (-1)⟩)).negate :: (LinAtom.pos ⟨(-3), 1, 0⟩) ::
        (LinAtom.pos ⟨0, 3, (-1)⟩) ::
        (LinAtom.pos ⟨(-2), 1, 0⟩) :: (LinAtom.pos ⟨(-3), 0, 1⟩) :: (LinAtom.pos ⟨(-1), (-1), 1⟩) ::
        ((LinAtom.pos ⟨1, 1, (-1)⟩)).negate :: coneAtomsYZ)
      (yz_n86) = true := by
  rw [yz_n86_def]; refine bndCertCheckYZ_branch ?_ ?_
  · rw [yz_n85_def]; refine bndCertCheckYZ_branch ?_ ?_
    · decide
    · decide
  · decide

private lemma certDiff4YZ_sub14 :
    bndCertCheckYZ (-28)
      (      ((LinAtom.pos ⟨(-3), (-1), 1⟩)).negate :: (LinAtom.pos ⟨(-1), 3, (-1)⟩) ::
        ((LinAtom.pos ⟨3, 1, (-1)⟩)).negate :: (LinAtom.pos ⟨(-3), 1, 0⟩) ::
        (LinAtom.pos ⟨0, 3, (-1)⟩) ::
        (LinAtom.pos ⟨(-2), 1, 0⟩) :: (LinAtom.pos ⟨(-3), 0, 1⟩) :: (LinAtom.pos ⟨(-1), (-1), 1⟩) ::
        ((LinAtom.pos ⟨1, 1, (-1)⟩)).negate :: coneAtomsYZ)
      (yz_n91) = true := by
  rw [yz_n91_def]; refine bndCertCheckYZ_branch ?_ ?_
  · rw [yz_n90_def]; refine bndCertCheckYZ_branch ?_ ?_
    · decide
    · rw [yz_n89_def]; refine bndCertCheckYZ_branch ?_ ?_
      · rw [yz_n88_def]; refine bndCertCheckYZ_branch ?_ ?_
        · decide
        · decide
      · decide
  · decide

private lemma certDiff4YZ_sub15 :
    bndCertCheckYZ (-28)
      (      ((LinAtom.pos ⟨(-1), 3, (-1)⟩)).negate :: ((LinAtom.pos ⟨3, 1, (-1)⟩)).negate ::
        (LinAtom.pos ⟨(-3), 1, 0⟩) ::
        (LinAtom.pos ⟨0, 3, (-1)⟩) :: (LinAtom.pos ⟨(-2), 1, 0⟩) :: (LinAtom.pos ⟨(-3), 0, 1⟩) ::
        (LinAtom.pos ⟨(-1), (-1), 1⟩) :: ((LinAtom.pos ⟨1, 1, (-1)⟩)).negate :: coneAtomsYZ)
      ((.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk1156, yz_fk1157, yz_fk48, yz_fk1158
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk740, yz_fk60, yz_fk49, yz_fk1159
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk740,
            yz_fk40, yz_fk48, yz_fk740, yz_fk60, yz_fk49, yz_fk1160
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk144, yz_fk1, yz_fk58, yz_fk1161
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk950, yz_fk760, yz_fk49, yz_fk1162
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk950, yz_fk760, yz_fk49, yz_fk947
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk947
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk146, yz_fk7, yz_fk58, yz_fk1163
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk947
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk148, yz_fk16, yz_fk58, yz_fk1164
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk113,
            yz_fk47, yz_fk58, yz_fk113, yz_fk749, yz_fk199, yz_fk51
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk947
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk962, yz_fk199, yz_fk1165
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk950, yz_fk760, yz_fk49, yz_fk1162
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk950, yz_fk760, yz_fk49, yz_fk947
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk947
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk146, yz_fk7, yz_fk58, yz_fk1163
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk52,
            yz_fk2, yz_fk58, yz_fk52, yz_fk966, yz_fk199, yz_fk753
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk1166], yz_eP 0 [yz_fk1166],
        yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk757], yz_eP 0 [yz_fk1167],
        yz_eP 0 [yz_fk1168], yz_eP 0 [yz_fk1169], yz_eP 0 [yz_fk1168],
        yz_eP 0 [yz_fk970], yz_eP 0 [yz_fk947], yz_eP 0 [yz_fk947],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk1170],
        yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk1171], yz_eP 0 [yz_fk947],
        yz_eP 0 [yz_fk947], yz_eP 0 [yz_fk974], yz_eP 0 [yz_fk974],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk174], yz_eP 0 [yz_fk174],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1172], yz_eP 0 [yz_fk1173],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk1170], yz_eP 0 [yz_fk973], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk763], yz_eP 0 [yz_fk763],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1171],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk70],
        yz_eP 0 [yz_fk70], yz_eP 0 [yz_fk753], yz_eP 0 [yz_fk753],
        yz_eP 0 [yz_fk1174], yz_eP 0 [yz_fk1174], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk769], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk978], yz_eP 0 [yz_fk1175], yz_eP 0 [yz_fk1176],
        yz_eP 0 [yz_fk1177], yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk1176],
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk1161], yz_eP 0 [yz_fk51], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk189], yz_eP 0 [yz_fk189], yz_eN (-1),
        yz_eP 0 [yz_fk1171], yz_eP 0 [yz_fk1175], yz_eP 0 [yz_fk1176],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131],
        yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk131], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk983], yz_eP 0 [yz_fk983],
        yz_eN (-1), yz_eP 0 [yz_fk1171], yz_eP 0 [yz_fk1178],
        yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk1171], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk778], yz_eP 0 [yz_fk1179], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk1180], yz_eP 0 [yz_fk769], yz_eP 0 [yz_fk62],
        yz_eN (-1), yz_eP 0 [yz_fk1181]])) = true := by
  decide

private lemma certDiff4YZ_sub16 :
    bndCertCheckYZ (-28)
      (      ((LinAtom.pos ⟨(-3), 1, 0⟩)).negate :: (LinAtom.pos ⟨0, 3, (-1)⟩) ::
        (LinAtom.pos ⟨(-2), 1, 0⟩) ::
        (LinAtom.pos ⟨(-3), 0, 1⟩) :: (LinAtom.pos ⟨(-1), (-1), 1⟩) ::
        ((LinAtom.pos ⟨1, 1, (-1)⟩)).negate ::
        coneAtomsYZ)
      (yz_n97) = true := by
  rw [yz_n97_def]; refine bndCertCheckYZ_branch ?_ ?_
  · rw [yz_n96_def]; refine bndCertCheckYZ_branch ?_ ?_
    · rw [yz_n95_def]; refine bndCertCheckYZ_branch ?_ ?_
      · decide
      · decide
    · decide
  · decide

private lemma certDiff4YZ_sub17 :
    bndCertCheckYZ (-28)
      (      ((LinAtom.pos ⟨0, 3, (-1)⟩)).negate :: (LinAtom.pos ⟨(-2), 1, 0⟩) ::
        (LinAtom.pos ⟨(-3), 0, 1⟩) ::
        (LinAtom.pos ⟨(-1), (-1), 1⟩) :: ((LinAtom.pos ⟨1, 1, (-1)⟩)).negate :: coneAtomsYZ)
      (yz_n100) = true := by
  rw [yz_n100_def]; refine bndCertCheckYZ_branch ?_ ?_
  · rw [yz_n99_def]; refine bndCertCheckYZ_branch ?_ ?_
    · decide
    · decide
  · decide

private lemma certDiff4YZ_sub18 :
    bndCertCheckYZ (-28)
      (      ((LinAtom.pos ⟨(-2), 1, 0⟩)).negate :: (LinAtom.pos ⟨(-3), 0, 1⟩) ::
        (LinAtom.pos ⟨(-1), (-1), 1⟩) ::
        ((LinAtom.pos ⟨1, 1, (-1)⟩)).negate :: coneAtomsYZ)
      (yz_n109) = true := by
  rw [yz_n109_def]; refine bndCertCheckYZ_branch ?_ ?_
  · rw [yz_n103_def]; refine bndCertCheckYZ_branch ?_ ?_
    · rw [yz_n102_def]; refine bndCertCheckYZ_branch ?_ ?_
      · decide
      · decide
    · decide
  · rw [yz_n108_def]; refine bndCertCheckYZ_branch ?_ ?_
    · rw [yz_n107_def]; refine bndCertCheckYZ_branch ?_ ?_
      · rw [yz_n105_def]; refine bndCertCheckYZ_branch ?_ ?_
        · rw [yz_n104_def]; refine bndCertCheckYZ_branch ?_ ?_
          · decide
          · decide
        · decide
      · rw [yz_n106_def]; refine bndCertCheckYZ_branch ?_ ?_
        · decide
        · decide
    · decide

private lemma certDiff4YZ_sub19 :
    bndCertCheckYZ (-28)
      (      ((LinAtom.pos ⟨(-3), 0, 1⟩)).negate :: (LinAtom.pos ⟨(-1), (-1), 1⟩) ::
        ((LinAtom.pos ⟨1, 1, (-1)⟩)).negate ::
        coneAtomsYZ)
      (yz_n113) = true := by
  rw [yz_n113_def]; refine bndCertCheckYZ_branch ?_ ?_
  · rw [yz_n111_def]; refine bndCertCheckYZ_branch ?_ ?_
    · decide
    · decide
  · rw [yz_n112_def]; refine bndCertCheckYZ_branch ?_ ?_
    · decide
    · decide

private lemma certDiff4YZ_sub20 :
    bndCertCheckYZ (-28)
      (      ((LinAtom.pos ⟨(-1), (-1), 1⟩)).negate :: ((LinAtom.pos ⟨1, 1, (-1)⟩)).negate ::
        coneAtomsYZ)
      (yz_n118) = true := by
  rw [yz_n118_def]; refine bndCertCheckYZ_branch ?_ ?_
  · rw [yz_n117_def]; refine bndCertCheckYZ_branch ?_ ?_
    · rw [yz_n116_def]; refine bndCertCheckYZ_branch ?_ ?_
      · rw [yz_n115_def]; refine bndCertCheckYZ_branch ?_ ?_
        · decide
        · decide
      · decide
    · decide
  · decide

private lemma certDiff4YZ_left :
    bndCertCheckYZ (-28) (LinAtom.pos ⟨1, 1, (-1)⟩ :: coneAtomsYZ) yz_n52 = true := by
  rw [yz_n52_def]; refine bndCertCheckYZ_branch ?_ ?_
  · rw [yz_n26_def]; refine bndCertCheckYZ_branch ?_ ?_
    · exact certDiff4YZ_sub1
    · exact certDiff4YZ_sub2
  · rw [yz_n51_def]; refine bndCertCheckYZ_branch ?_ ?_
    · exact certDiff4YZ_sub3
    · rw [yz_n50_def]; refine bndCertCheckYZ_branch ?_ ?_
      · rw [yz_n46_def]; refine bndCertCheckYZ_branch ?_ ?_
        · exact certDiff4YZ_sub4
        · exact certDiff4YZ_sub5
      · exact certDiff4YZ_sub6

private lemma certDiff4YZ_right :
    bndCertCheckYZ (-28) ((LinAtom.pos ⟨1, 1, (-1)⟩).negate :: coneAtomsYZ) yz_n119 = true := by
  rw [yz_n119_def]; refine bndCertCheckYZ_branch ?_ ?_
  · rw [yz_n114_def]; refine bndCertCheckYZ_branch ?_ ?_
    · rw [yz_n110_def]; refine bndCertCheckYZ_branch ?_ ?_
      · rw [yz_n101_def]; refine bndCertCheckYZ_branch ?_ ?_
        · rw [yz_n98_def]; refine bndCertCheckYZ_branch ?_ ?_
          · rw [yz_n94_def]; refine bndCertCheckYZ_branch ?_ ?_
            · rw [yz_n75_def]; refine bndCertCheckYZ_branch ?_ ?_
              · rw [yz_n74_def]; refine bndCertCheckYZ_branch ?_ ?_
                · exact certDiff4YZ_sub7
                · rw [yz_n73_def]; refine bndCertCheckYZ_branch ?_ ?_
                  · exact certDiff4YZ_sub8
                  · rw [yz_n72_def]; refine bndCertCheckYZ_branch ?_ ?_
                    · exact certDiff4YZ_sub9
                    · exact certDiff4YZ_sub10
              · exact certDiff4YZ_sub11
            · rw [yz_n93_def]; refine bndCertCheckYZ_branch ?_ ?_
              · rw [yz_n92_def]; refine bndCertCheckYZ_branch ?_ ?_
                · rw [yz_n87_def]; refine bndCertCheckYZ_branch ?_ ?_
                  · exact certDiff4YZ_sub12
                  · exact certDiff4YZ_sub13
                · exact certDiff4YZ_sub14
              · exact certDiff4YZ_sub15
          · exact certDiff4YZ_sub16
        · exact certDiff4YZ_sub17
      · exact certDiff4YZ_sub18
    · exact certDiff4YZ_sub19
  · exact certDiff4YZ_sub20

/-- Verification of `certDiff4YZ` on `coneAtomsYZ`. -/
theorem certDiff4YZ_valid :
    certDiff4YZ.check polyDiff4YZVal (-28) coneAtomsYZ = true := by
  rw [← bndCertCheckYZ_eq, certDiff4YZ_def]
  exact bndCertCheckYZ_branch certDiff4YZ_left certDiff4YZ_right

end Papers.arxiv_2410_15329

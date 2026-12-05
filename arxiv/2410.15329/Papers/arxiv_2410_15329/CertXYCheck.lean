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

public import Papers.arxiv_2410_15329.CertXYDefs

/-!
# Branch-and-Bound Certificate Verification for `certDiff4XY`

Verifies `certDiff4XY` against `polyDiff4XYVal` on `coneAtoms`.
-/

public section

namespace Papers.arxiv_2410_15329

private lemma certDiff4XY_sub1 :
    bndCertCheckXY (-22)
      (      (LinAtom.pos ⟨(-3), 1, 0⟩) :: (LinAtom.pos ⟨(-2), 1, 0⟩) ::
        (LinAtom.pos ⟨(-1), (-1), 1⟩) :: coneAtoms)
      (xy_n13) = true := by
  rw [xy_n13_def]; refine bndCertCheckXY_branch ?_ ?_
  · rw [xy_n10_def]; refine bndCertCheckXY_branch ?_ ?_
    · decide
    · rw [xy_n9_def]; refine bndCertCheckXY_branch ?_ ?_
      · rw [xy_n8_def]; refine bndCertCheckXY_branch ?_ ?_
        · rw [xy_n7_def]; refine bndCertCheckXY_branch ?_ ?_
          · decide
          · rw [xy_n6_def]; refine bndCertCheckXY_branch ?_ ?_
            · decide
            · decide
        · decide
      · decide
  · rw [xy_n12_def]; refine bndCertCheckXY_branch ?_ ?_
    · rw [xy_n11_def]; refine bndCertCheckXY_branch ?_ ?_
      · decide
      · decide
    · decide

private lemma certDiff4XY_sub2 :
    bndCertCheckXY (-22)
      (      (LinAtom.pos ⟨0, 3, (-1)⟩) :: ((LinAtom.pos ⟨(-3), 1, 0⟩)).negate ::
        (LinAtom.pos ⟨(-2), 1, 0⟩) ::
        (LinAtom.pos ⟨(-1), (-1), 1⟩) :: coneAtoms)
      (xy_n21) = true := by
  rw [xy_n21_def]; refine bndCertCheckXY_branch ?_ ?_
  · rw [xy_n19_def]; refine bndCertCheckXY_branch ?_ ?_
    · rw [xy_n17_def]; refine bndCertCheckXY_branch ?_ ?_
      · rw [xy_n14_def]; refine bndCertCheckXY_branch ?_ ?_
        · decide
        · decide
      · rw [xy_n16_def]; refine bndCertCheckXY_branch ?_ ?_
        · decide
        · rw [xy_n15_def]; refine bndCertCheckXY_branch ?_ ?_
          · decide
          · decide
    · rw [xy_n18_def]; refine bndCertCheckXY_branch ?_ ?_
      · decide
      · decide
  · rw [xy_n20_def]; refine bndCertCheckXY_branch ?_ ?_
    · decide
    · decide

private lemma certDiff4XY_sub3 :
    bndCertCheckXY (-22)
      (      ((LinAtom.pos ⟨0, 3, (-1)⟩)).negate :: ((LinAtom.pos ⟨(-3), 1, 0⟩)).negate ::
        (LinAtom.pos ⟨(-2), 1, 0⟩) ::
        (LinAtom.pos ⟨(-1), (-1), 1⟩) :: coneAtoms)
      (xy_n24) = true := by
  rw [xy_n24_def]; refine bndCertCheckXY_branch ?_ ?_
  · rw [xy_n23_def]; refine bndCertCheckXY_branch ?_ ?_
    · rw [xy_n22_def]; refine bndCertCheckXY_branch ?_ ?_
      · decide
      · decide
    · decide
  · decide

private lemma certDiff4XY_sub4 :
    bndCertCheckXY (-22)
      (      (LinAtom.pos ⟨3, 0, (-1)⟩) :: (LinAtom.pos ⟨0, 3, (-1)⟩) ::
        (LinAtom.pos ⟨2, (-1), 0⟩) ::
        ((LinAtom.pos ⟨(-2), 1, 0⟩)).negate :: (LinAtom.pos ⟨(-1), (-1), 1⟩) :: coneAtoms)
      (xy_n29) = true := by
  rw [xy_n29_def]; refine bndCertCheckXY_branch ?_ ?_
  · rw [xy_n28_def]; refine bndCertCheckXY_branch ?_ ?_
    · rw [xy_n27_def]; refine bndCertCheckXY_branch ?_ ?_
      · decide
      · decide
    · decide
  · decide

private lemma certDiff4XY_sub5 :
    bndCertCheckXY (-22)
      (      (LinAtom.pos ⟨(-3), 0, 1⟩) :: ((LinAtom.pos ⟨3, 0, (-1)⟩)).negate ::
        (LinAtom.pos ⟨0, 3, (-1)⟩) ::
        (LinAtom.pos ⟨2, (-1), 0⟩) :: ((LinAtom.pos ⟨(-2), 1, 0⟩)).negate ::
        (LinAtom.pos ⟨(-1), (-1), 1⟩) ::
        coneAtoms)
      (xy_n40) = true := by
  rw [xy_n40_def]; refine bndCertCheckXY_branch ?_ ?_
  · rw [xy_n39_def]; refine bndCertCheckXY_branch ?_ ?_
    · rw [xy_n38_def]; refine bndCertCheckXY_branch ?_ ?_
      · rw [xy_n37_def]; refine bndCertCheckXY_branch ?_ ?_
        · rw [xy_n36_def]; refine bndCertCheckXY_branch ?_ ?_
          · rw [xy_n31_def]; refine bndCertCheckXY_branch ?_ ?_
            · decide
            · rw [xy_n30_def]; refine bndCertCheckXY_branch ?_ ?_
              · decide
              · decide
          · rw [xy_n35_def]; refine bndCertCheckXY_branch ?_ ?_
            · decide
            · rw [xy_n34_def]; refine bndCertCheckXY_branch ?_ ?_
              · rw [xy_n33_def]; refine bndCertCheckXY_branch ?_ ?_
                · decide
                · rw [xy_n32_def]; refine bndCertCheckXY_branch ?_ ?_
                  · decide
                  · decide
              · decide
        · decide
      · decide
    · decide
  · decide

private lemma certDiff4XY_sub6 :
    bndCertCheckXY (-22)
      (      ((LinAtom.pos ⟨(-3), 0, 1⟩)).negate :: ((LinAtom.pos ⟨3, 0, (-1)⟩)).negate ::
        (LinAtom.pos ⟨0, 3, (-1)⟩) ::
        (LinAtom.pos ⟨2, (-1), 0⟩) :: ((LinAtom.pos ⟨(-2), 1, 0⟩)).negate ::
        (LinAtom.pos ⟨(-1), (-1), 1⟩) ::
        coneAtoms)
      (xy_n41) = true := by
  rw [xy_n41_def]; refine bndCertCheckXY_branch ?_ ?_
  · decide
  · decide

private lemma certDiff4XY_sub7 :
    bndCertCheckXY (-22)
      (      (LinAtom.pos ⟨(-3), (-1), 1⟩) :: (LinAtom.pos ⟨0, (-3), 1⟩) ::
        ((LinAtom.pos ⟨0, 3, (-1)⟩)).negate ::
        (LinAtom.pos ⟨2, (-1), 0⟩) :: ((LinAtom.pos ⟨(-2), 1, 0⟩)).negate ::
        (LinAtom.pos ⟨(-1), (-1), 1⟩) ::
        coneAtoms)
      (xy_n54) = true := by
  rw [xy_n54_def]; refine bndCertCheckXY_branch ?_ ?_
  · rw [xy_n48_def]; refine bndCertCheckXY_branch ?_ ?_
    · rw [xy_n45_def]; refine bndCertCheckXY_branch ?_ ?_
      · rw [xy_n44_def]; refine bndCertCheckXY_branch ?_ ?_
        · decide
        · decide
      · decide
    · rw [xy_n47_def]; refine bndCertCheckXY_branch ?_ ?_
      · decide
      · rw [xy_n46_def]; refine bndCertCheckXY_branch ?_ ?_
        · decide
        · decide
  · rw [xy_n53_def]; refine bndCertCheckXY_branch ?_ ?_
    · rw [xy_n51_def]; refine bndCertCheckXY_branch ?_ ?_
      · decide
      · rw [xy_n50_def]; refine bndCertCheckXY_branch ?_ ?_
        · rw [xy_n49_def]; refine bndCertCheckXY_branch ?_ ?_
          · decide
          · decide
        · decide
    · rw [xy_n52_def]; refine bndCertCheckXY_branch ?_ ?_
      · decide
      · decide

private lemma certDiff4XY_sub8 :
    bndCertCheckXY (-22)
      (      ((LinAtom.pos ⟨(-3), (-1), 1⟩)).negate :: (LinAtom.pos ⟨0, (-3), 1⟩) ::
        ((LinAtom.pos ⟨0, 3, (-1)⟩)).negate ::
        (LinAtom.pos ⟨2, (-1), 0⟩) :: ((LinAtom.pos ⟨(-2), 1, 0⟩)).negate ::
        (LinAtom.pos ⟨(-1), (-1), 1⟩) ::
        coneAtoms)
      (xy_n55) = true := by
  rw [xy_n55_def]; refine bndCertCheckXY_branch ?_ ?_
  · decide
  · decide

private lemma certDiff4XY_sub9 :
    bndCertCheckXY (-22)
      (      ((LinAtom.pos ⟨0, (-3), 1⟩)).negate :: ((LinAtom.pos ⟨0, 3, (-1)⟩)).negate ::
        (LinAtom.pos ⟨2, (-1), 0⟩) ::
        ((LinAtom.pos ⟨(-2), 1, 0⟩)).negate :: (LinAtom.pos ⟨(-1), (-1), 1⟩) :: coneAtoms)
      (xy_n57) = true := by
  rw [xy_n57_def]; refine bndCertCheckXY_branch ?_ ?_
  · decide
  · decide

private lemma certDiff4XY_sub10 :
    bndCertCheckXY (-22)
      (      ((LinAtom.pos ⟨2, (-1), 0⟩)).negate :: ((LinAtom.pos ⟨(-2), 1, 0⟩)).negate ::
        (LinAtom.pos ⟨(-1), (-1), 1⟩) ::
        coneAtoms)
      (xy_n63) = true := by
  rw [xy_n63_def]; refine bndCertCheckXY_branch ?_ ?_
  · rw [xy_n60_def]; refine bndCertCheckXY_branch ?_ ?_
    · decide
    · decide
  · rw [xy_n62_def]; refine bndCertCheckXY_branch ?_ ?_
    · rw [xy_n61_def]; refine bndCertCheckXY_branch ?_ ?_
      · decide
      · decide
    · decide

private lemma certDiff4XY_sub11 :
    bndCertCheckXY (-22)
      (      (LinAtom.pos ⟨3, (-1), (-1)⟩) :: (LinAtom.pos ⟨2, 0, (-1)⟩) ::
        (LinAtom.pos ⟨3, (-1), 0⟩) ::
        (LinAtom.pos ⟨1, 1, (-1)⟩) :: ((LinAtom.pos ⟨(-1), (-1), 1⟩)).negate :: coneAtoms)
      (xy_n71) = true := by
  rw [xy_n71_def]; refine bndCertCheckXY_branch ?_ ?_
  · rw [xy_n70_def]; refine bndCertCheckXY_branch ?_ ?_
    · rw [xy_n66_def]; refine bndCertCheckXY_branch ?_ ?_
      · decide
      · decide
    · rw [xy_n69_def]; refine bndCertCheckXY_branch ?_ ?_
      · rw [xy_n68_def]; refine bndCertCheckXY_branch ?_ ?_
        · rw [xy_n67_def]; refine bndCertCheckXY_branch ?_ ?_
          · decide
          · decide
        · decide
      · decide
  · decide

private lemma certDiff4XY_sub12 :
    bndCertCheckXY (-22)
      (      ((LinAtom.pos ⟨3, (-1), (-1)⟩)).negate :: (LinAtom.pos ⟨2, 0, (-1)⟩) ::
        (LinAtom.pos ⟨3, (-1), 0⟩) ::
        (LinAtom.pos ⟨1, 1, (-1)⟩) :: ((LinAtom.pos ⟨(-1), (-1), 1⟩)).negate :: coneAtoms)
      (xy_n77) = true := by
  rw [xy_n77_def]; refine bndCertCheckXY_branch ?_ ?_
  · rw [xy_n76_def]; refine bndCertCheckXY_branch ?_ ?_
    · rw [xy_n75_def]; refine bndCertCheckXY_branch ?_ ?_
      · rw [xy_n74_def]; refine bndCertCheckXY_branch ?_ ?_
        · rw [xy_n73_def]; refine bndCertCheckXY_branch ?_ ?_
          · decide
          · rw [xy_n72_def]; refine bndCertCheckXY_branch ?_ ?_
            · decide
            · decide
        · decide
      · decide
    · decide
  · decide

private lemma certDiff4XY_sub13 :
    bndCertCheckXY (-22)
      (      ((LinAtom.pos ⟨2, 0, (-1)⟩)).negate :: (LinAtom.pos ⟨3, (-1), 0⟩) ::
        (LinAtom.pos ⟨1, 1, (-1)⟩) ::
        ((LinAtom.pos ⟨(-1), (-1), 1⟩)).negate :: coneAtoms)
      (xy_n85) = true := by
  rw [xy_n85_def]; refine bndCertCheckXY_branch ?_ ?_
  · rw [xy_n83_def]; refine bndCertCheckXY_branch ?_ ?_
    · rw [xy_n81_def]; refine bndCertCheckXY_branch ?_ ?_
      · rw [xy_n79_def]; refine bndCertCheckXY_branch ?_ ?_
        · decide
        · decide
      · rw [xy_n80_def]; refine bndCertCheckXY_branch ?_ ?_
        · decide
        · decide
    · rw [xy_n82_def]; refine bndCertCheckXY_branch ?_ ?_
      · decide
      · decide
  · rw [xy_n84_def]; refine bndCertCheckXY_branch ?_ ?_
    · decide
    · decide

private lemma certDiff4XY_sub14 :
    bndCertCheckXY (-22)
      (      ((LinAtom.pos ⟨3, (-1), 0⟩)).negate :: (LinAtom.pos ⟨1, 1, (-1)⟩) ::
        ((LinAtom.pos ⟨(-1), (-1), 1⟩)).negate ::
        coneAtoms)
      (xy_n91) = true := by
  rw [xy_n91_def]; refine bndCertCheckXY_branch ?_ ?_
  · rw [xy_n90_def]; refine bndCertCheckXY_branch ?_ ?_
    · rw [xy_n89_def]; refine bndCertCheckXY_branch ?_ ?_
      · decide
      · rw [xy_n88_def]; refine bndCertCheckXY_branch ?_ ?_
        · rw [xy_n87_def]; refine bndCertCheckXY_branch ?_ ?_
          · decide
          · decide
        · decide
    · decide
  · decide

private lemma certDiff4XY_sub15 :
    bndCertCheckXY (-22)
      (      ((LinAtom.pos ⟨1, 1, (-1)⟩)).negate :: ((LinAtom.pos ⟨(-1), (-1), 1⟩)).negate ::
        coneAtoms)
      (xy_n95) = true := by
  rw [xy_n95_def]; refine bndCertCheckXY_branch ?_ ?_
  · decide
  · rw [xy_n94_def]; refine bndCertCheckXY_branch ?_ ?_
    · rw [xy_n93_def]; refine bndCertCheckXY_branch ?_ ?_
      · decide
      · decide
    · decide

/-- Verification of `certDiff4XY` on `coneAtoms`. -/
theorem certDiff4XY_valid :
    certDiff4XY.check polyDiff4XYVal (-22) coneAtoms = true := by
  rw [← bndCertCheckXY_eq]
  rw [certDiff4XY_def]; refine bndCertCheckXY_branch ?_ ?_
  · rw [xy_n65_def]; refine bndCertCheckXY_branch ?_ ?_
    · rw [xy_n26_def]; refine bndCertCheckXY_branch ?_ ?_
      · exact certDiff4XY_sub1
      · rw [xy_n25_def]; refine bndCertCheckXY_branch ?_ ?_
        · exact certDiff4XY_sub2
        · exact certDiff4XY_sub3
    · rw [xy_n64_def]; refine bndCertCheckXY_branch ?_ ?_
      · rw [xy_n59_def]; refine bndCertCheckXY_branch ?_ ?_
        · rw [xy_n43_def]; refine bndCertCheckXY_branch ?_ ?_
          · exact certDiff4XY_sub4
          · rw [xy_n42_def]; refine bndCertCheckXY_branch ?_ ?_
            · exact certDiff4XY_sub5
            · exact certDiff4XY_sub6
        · rw [xy_n58_def]; refine bndCertCheckXY_branch ?_ ?_
          · rw [xy_n56_def]; refine bndCertCheckXY_branch ?_ ?_
            · exact certDiff4XY_sub7
            · exact certDiff4XY_sub8
          · exact certDiff4XY_sub9
      · exact certDiff4XY_sub10
  · rw [xy_n96_def]; refine bndCertCheckXY_branch ?_ ?_
    · rw [xy_n92_def]; refine bndCertCheckXY_branch ?_ ?_
      · rw [xy_n86_def]; refine bndCertCheckXY_branch ?_ ?_
        · rw [xy_n78_def]; refine bndCertCheckXY_branch ?_ ?_
          · exact certDiff4XY_sub11
          · exact certDiff4XY_sub12
        · exact certDiff4XY_sub13
      · exact certDiff4XY_sub14
    · exact certDiff4XY_sub15

end Papers.arxiv_2410_15329

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dharmendra Kumar Singh, "On Generalized
   Free Electron Laser Equation", arXiv:2411.00014, https://arxiv.org/abs/2411.00014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00014.RLGeneralizedFEL
public import Papers.arxiv_2411_00014.CaputoGeneralizedFEL

/-!
# Existence and Uniqueness Theorems for the Generalized Free Electron Laser Equation

Re-exports Theorems 2.1 (`rlFELSolution_solves`, `existsUnique_rlFELSolution`) and 2.2
(`caputoFELSolution_solves`, `existsUnique_caputoFELSolution`) from Dharmendra Kumar Singh,
*On Generalized Free Electron Laser Equation* (`arXiv:2411.00014`, Section 2).
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Zhenjian Lu, Mikito
   Nanashima, "Optimal Coding for Randomized Kolmogorov Complexity and Its Applications",
   arXiv:2409.12744, https://arxiv.org/abs/2409.12744. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12744.AmpCodec
public import Papers.arxiv_2409_12744.ArithmeticCodec
public import Papers.arxiv_2409_12744.ArithmeticCoding
public import Papers.arxiv_2409_12744.AvgHardness
public import Papers.arxiv_2409_12744.AvgHardnessPart1
public import Papers.arxiv_2409_12744.AvgHardnessPart2
public import Papers.arxiv_2409_12744.AvgHardnessPart3
public import Papers.arxiv_2409_12744.BinaryParamBridge
public import Papers.arxiv_2409_12744.ChernoffHash
public import Papers.arxiv_2409_12744.ComputablePairCoding
public import Papers.arxiv_2409_12744.Definitions
public import Papers.arxiv_2409_12744.DistInverter
public import Papers.arxiv_2409_12744.DistInverterSampler
public import Papers.arxiv_2409_12744.Extrapolation
public import Papers.arxiv_2409_12744.IOAmplification
public import Papers.arxiv_2409_12744.IOCondEPPRGPart1
public import Papers.arxiv_2409_12744.IOCondEPPRGPart2
public import Papers.arxiv_2409_12744.IOPRG
public import Papers.arxiv_2409_12744.KolmogorovBridges
public import Papers.arxiv_2409_12744.LevinCoding
public import Papers.arxiv_2409_12744.NBPCoding
public import Papers.arxiv_2409_12744.NextBitExtrapolation
public import Papers.arxiv_2409_12744.NextBitPredictor
public import Papers.arxiv_2409_12744.OptimalCoding
public import Papers.arxiv_2409_12744.Preliminaries
public import Papers.arxiv_2409_12744.REPredCoding
public import Papers.arxiv_2409_12744.RKSimulation
public import Papers.arxiv_2409_12744.RefutedHMSTech
public import Papers.arxiv_2409_12744.SeqExtrapolation
public import Papers.arxiv_2409_12744.ShallowAndCoding
public import Papers.arxiv_2409_12744.SymmetryOfInfo
public import Papers.arxiv_2409_12744.SymmetryOfInfoAELemmas
public import Papers.arxiv_2409_12744.SymmetryOfInfoAEOWF
public import Papers.arxiv_2409_12744.SymmetryOfInfoCoding
public import Papers.arxiv_2409_12744.SymmetryOfInfoIO
public import Papers.arxiv_2409_12744.SymmetryOfInfoIOBase
public import Papers.arxiv_2409_12744.UniformHMS
public import Papers.arxiv_2409_12744.UniformIL
public import Papers.arxiv_2409_12744.UniversalPKDist
import CslibFrontier.Probability.BitString

/-!
# Formalization of arXiv:2409.12744

Root umbrella module exporting the Lean 4 formalization of Shuichi Hirahara, Zhenjian Lu, and
Mikito Nanashima, *Optimal Coding for Randomized Kolmogorov Complexity and Its Applications*
(`arXiv:2409.12744`).
-/

namespace Papers.arxiv_2409_12744

open Cslib

-- Intended-domain non-vacuity and headline witnesses
example : PolySamplable BitString.uniformList id := polySamplable_uniformList
example := hmsTech_nonvacuous
example := @disprove_HMS_tech
example := @disprove_HMS_tech_bits
example := @counterexample_prop_large_conditional
example := @valid_typo_witness
example := @lp_typo_witness
example := @owf_rkt_lam_one_witness
example := @thm_nbpToCoding
example := @thm_optimalCodingIO
example := @thm_optimalCodingAE
example := @thm_optAvgCodingApprox
example := @thm_almostOptWstCoding
example := @thm_charOWF
example := @thm_OWF_io
example := @thm_OWF_ae
example := @lemma_validVerifier
example := @lemma_liuPassMinRKT
example := @lemma_lpOwfCond
example := @thm_owfRkt

end Papers.arxiv_2409_12744

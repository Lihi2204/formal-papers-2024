module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lairez, Aleksandr Storozhenko,
   "Conway's cosmological theorem and automata theory", arXiv:2409.20341,
   https://arxiv.org/abs/2409.20341, DOI: https://doi.org/10.1080/00029890.2025.2549225.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20341.SplittingCerts1

/-!
# Splitting Theorem Certificates (Steps 6–9 and Fixed Point)

Bit-packed minimal DFAs for `L_in(Audio_+^n)` (`n = 6, 7, 8`, Table 1), the exact
21-state splitting recognizer `R_split` (Table 2 of `arXiv:2409.20341`), and
kernel-checked `MealyStepCert` bisimulation proofs up to the fixed point `n = 9`.
-/

namespace Papers.arxiv_2409_20341

public section

/-- Minimal DFA for `L_in(Audio_+^6)` (29 states, Table 1). -/
@[expose] def splitStepCompactDFA_6 : CompactDFA where
  alphabetSize := 5
  numStates := 29
  start := 0
  deadCode := 63
  transDepth := 2
  transShift := 3
  transSlotMask := 7
  stateBits := 6
  stateMask := 63
  transTree :=
    .node
      (.node
        (.leaf 0x2040cf046fff3bf1840c234c2c30812842420481031c11840c2140103081)
        (.leaf 0xfccffffffffffcdfd76885bf6da658284fc204c5c308128bfc717f3133d6))
      (.node
        (.leaf 0x2040ff07ffff23f1840c2fccfc308130c0c204afff5542844c2048491fd0)
        (.leaf 0x3ffff3fffcbfffffffd3fffffffdcfff3133ff))
  acceptDepth := 0
  acceptTree :=
    .leaf 0xebfff

/-- Minimal DFA for `L_in(Audio_+^7)` (28 states, Table 1). -/
@[expose] def splitStepCompactDFA_7 : CompactDFA where
  alphabetSize := 5
  numStates := 28
  start := 0
  deadCode := 63
  transDepth := 2
  transShift := 3
  transSlotMask := 7
  stateBits := 6
  stateMask := 63
  transTree :=
    .node
      (.node
        (.leaf 0x2040cf046fff3bf1840c234c2c30812842420481031c11840c2140103081)
        (.leaf 0xfcc4cffff33ffffffffff37f699617284fc204c58308128bfc717f3133d5))
      (.node
        (.leaf 0x2040ff07ffff23f1840c2fccfc308130c0c204afff3942844c2048491fd0)
        (.leaf 0xffffcffff2ffffffff4ffffffff6ff))
  acceptDepth := 0
  acceptTree :=
    .leaf 0xebfff

/-- Minimal DFA for `L_in(Audio_+^8)` (27 states, Table 1). -/
@[expose] def splitStepCompactDFA_8 : CompactDFA where
  alphabetSize := 5
  numStates := 27
  start := 0
  deadCode := 63
  transDepth := 2
  transShift := 3
  transSlotMask := 7
  stateBits := 6
  stateMask := 63
  transTree :=
    .node
      (.node
        (.leaf 0x2040cf046fff3bf1840c234c2c30812842420481031c11840c2140103081)
        (.leaf 0xffffdafff33ffffffffff37f6585ff284fc204c58308128bfc717f3133d5))
      (.node
        (.leaf 0x2040ff07ffff23f1840c2fccfc308130c0c204afff3942844c2048491fd0)
        (.leaf 0x3ffff3fffcbfffffffd3fff))
  acceptDepth := 0
  acceptTree :=
    .leaf 0xebfff

/-- Exact 21-state splitting recognizer `R_split` (Table 2, states `S, a..t`). -/
@[expose] def splittingCompactDFA : CompactDFA where
  alphabetSize := 5
  numStates := 21
  start := 0
  deadCode := 63
  transDepth := 2
  transShift := 3
  transSlotMask := 7
  stateBits := 6
  stateMask := 63
  transTree :=
    .node
      (.node
        (.leaf 0x34a20404f287fc13ca1c604f28714134a1c4fcd28710334a1c4080287101)
        (.leaf 0x3f33ffff3141c404d2ff142ffffff0ff309191))
      (.node (.leaf 0x3d34bf43ffff3ff37ffcefccfc710130c1c404c2c710134afc404d289101) (.leaf 0x0))
  acceptDepth := 0
  acceptTree :=
    .leaf 0xcbfff

private def mealyCert_6 : MealyStepCert where
  numStates := 241
  checkDepth := 8
  treeDepth := 6
  tree :=
    .node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x2612088401e01c301c0d0602c14010201208038180a00410000401808020000)
                (.leaf 0x30200b054283b0c026601017cbc3a530121c0d8684038cd096202211c84333f))
              (.node
                (.leaf 0x1c7b3d1e4f031480ac452211ceff87f030200b054282b0c026601017cbc2a53)
                (.leaf 0x30200b05428b30c092cc1032d94b27f0121c0d86840b0cd092456491c84c23f)))
            (.node
              (.node
                (.leaf 0x964a2211c8432bf092452411c8431ff08c452210c84310e040201008041fc7f)
                (.leaf 0xac452211d82b0960ac452211c41f8ff026601017cbc625301c0d0608014618f))
              (.node
                (.leaf 0x8c452224484c9190ac552a14d205098030200b054281b0c0308f0b054284a84)
                (.leaf 0x92457611c85123f0ac452211dd710bf096ea2211c850aff092457491c850a3f))))
          (.node
            (.node
              (.node
                (.leaf 0x2634100cc6453ca030310b054281a8402612180401e020901c0d060bc141902)
                (.leaf 0x30b70b05428cacb026125b0401eca1308c45222d484c95c0ac452211c4050ff))
              (.node
                (.leaf 0x1c0d0621414b90f0ac452211d084096030200b05428130c026601017cbc1253)
                (.leaf 0xacd86bb5840f8ff096d52211c84faff08c452235084f97f0ac452211da6f8bf)))
            (.node
              (.node
                (.leaf 0x8c693419ccc51150ac653218cc45054030610b054281acb026601017cbc0253)
                (.leaf 0x1c0d0608014498f0121c0d8684048cd02612630401e59c301c0d06314145902))
              (.node
                (.leaf 0x2612508401e620901c2813a804a61470121c0d8693e6085026601017cbc2253)
                (.leaf 0x92451011c851a7f)))))
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x1c28138984a0147012080381848104101223110844033460301f0b054282a84)
                (.leaf 0x30ae0b054289acc092451011c84427f01c2813ab44a994f0121c0d86958988d))
              (.node
                (.leaf 0x96202211c85fc3f096802211c8432ff092451011c85fbff092453f91c84323f)
                (.leaf 0x8c452234484f93f0ac452211da0f87f092451011c84c27f08c452208084c1bf)))
            (.node
              (.node
                (.leaf 0xac552a14ca44050030510b0542812cb02612280401e12090304f0b054283a84)
                (.leaf 0x96202211c84bb3f092451011c84ba7f08c452208084b9bf08c452208085f9bf))
              (.node
                (.leaf 0x8c452226484e13f0ac452211d30e07f096972211c84d297092454b11c84d1da)
                (.leaf 0xac452211c4110ff096202211c850b3f092451011c850a7f08c45220808509bf))))
          (.node
            (.node
              (.node
                (.leaf 0x26121e8401e09c301c0d060f01409020121c0d8684000cd030201d8e872640c)
                (.leaf 0xac452211d7cc07f092455e91c84e23f08c45222f084e17f0ac452211d76e0bf))
              (.node
                (.leaf 0x968c2211c8442d70308b0b054289a8b092454511c84423f01c0d06224149907)
                (.leaf 0x96e42211c8512bf092457191c8511ff0ac452211dc5107f096e12211c850abf)))
            (.node
              (.node
                (.leaf 0x2612398401e61c301c0d061c81461020120803818e26041030200b05428030c)
                (.leaf 0xac452211c40e0ff096202211c84d33f092451011c84d27f0ac452211c40d0ff))
              (.node
                (.leaf 0x30a51d8e872b2920265a52160aeb1d108c45220808431bf0ac552a14d46b050)
                (.leaf 0x0))))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x26120f0401e29c301c0d060741429020121c0d868320085030170b054280284)
                (.leaf 0x96ab2211c84baff092455511c84ba3f08c45222a484b97f01208038184040cd))
              (.node
                (.leaf 0x8c45221f885f93f08c452208085fbbf0967d2211c85fabf092453e11c85f9ff)
                (.leaf 0xac452211c40c0ff02612678401e5a0901c2813b384a59470121c0d8699a5885)))
            (.node
              (.node
                (.leaf 0x2612270401e39c301c0d0608014018f01208038189a38410121c0d868981085)
                (.leaf 0x96202211c85fb3f092451011c85fa7f096c32211c84b2d7092456111c84b23f))
              (.node
                (.leaf 0x1c2d162545651480ac452211d28d056096932211c84ca9b092454911c84c9da)
                (.leaf 0x92457811c851a3f08c45223bc85197f0ac452211ddd18bf096ed2211c8512ff))))
          (.node
            (.node
              (.node
                (.leaf 0x30380b0542802cb026121b8401e21c301c0d060d814210201208038186a2041)
                (.leaf 0x30ba0b05428d2cc026125c8401ed21308c45220808451bf0121c0d86970d08d))
              (.node
                (.leaf 0x1208038191098450ac452211c41fb7f030870b05428ba8c02612430401eb9d3)
                (.leaf 0x92457011c8509ff08c452237c85093f096206f375b8fb3f08cdb6d081b2f9bf)))
            (.node
              (.node
                (.leaf 0x2612380401e220901c28139bc4a21470121c0d868dc20850966d361acd452bf)
                (.leaf 0x30200b05428cb0c092451011c84ca7f01c0d0608014c98f030200b054284b0c))
              (.node
                (.leaf 0xac452211d45f8bf030200b054280b0c026601017cbc0a5301c0d0608014098f)
                (.leaf 0x0)))))
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x1208038185c184101c2d160805643880302a0b05428128402612148401e11c3)
                (.leaf 0x30b40b054284acb01c2813acc4a49470121c0d8696448850302058ac15e430c))
              (.node
                (.leaf 0x30830b054283acb02612410401e3a090121c0d8690238850121c0d8684010cd)
                (.leaf 0x26601017cbc5a5301c0d0608014598f0121c0d8684058cd096d22211c84fabf)))
            (.node
              (.node
                (.leaf 0x1c28139744a19470121c0d868b818850305b1d8e87242920265a2c960ae41d1)
                (.leaf 0x120803819885841096202211c849b3f08c45220808499bf0ac452211c4098ff))
              (.node
                (.leaf 0x1c0d0608014218f0121c0d8684020cd0969e4ea713652ff092454d11c84e1ff)
                (.leaf 0x8c45220808519bf0ac452211c4118ff096202211c85133f092451011c85127f))))
          (.node
            (.node
              (.node
                (.leaf 0x30410b054282acb02612200401e2a0901c28138fc4a29470303e0b054280a84)
                (.leaf 0x121c0d8684060cd096202211c84533f092456011c84c1ff08c45222fc84c13f))
              (.node
                (.leaf 0x1c0d0623814490201208038191a484101c0d0608014198f0121c0d8684018cd)
                (.leaf 0x8c45223a085097f092457391c8519ff08c452239885193f0ac452211dcb187f)))
            (.node
              (.node
                (.leaf 0x1c0d0608014298f030760b054280acb026123a8401e0a0901c28139d04a0947)
                (.leaf 0x8c452232084c17f0ac452211d8ec0bf092451011c84e27f08c452208084e1bf))
              (.node
                (.leaf 0x92451011c84327f08c45222a085f97f096a72211c85faff092455311c85fa3f)
                (.leaf 0x0))))))

theorem splitStep_6_iff (w : List AugSym) :
    splitStepCompactDFA_6.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      ValidPlus w ∧
        splitStepCompactDFA_5.acceptsNat ((audioactivePlus w).map fun c ↦ c.toFin.val) = true := by
  exact mealyCert_6.sound splitStepCompactDFA_6 splitStepCompactDFA_5 rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) w

private def mealyCert_7 : MealyStepCert where
  numStates := 196
  checkDepth := 8
  treeDepth := 6
  tree :=
    .node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x2612088401e01c301c0d0602c14010201208038180a00410000401808020000)
                (.leaf 0x92455211c84b23f08c452228c84b17f01208038184040cd030200b054283b0c))
              (.node
                (.leaf 0x1c2d161e05631480ac452211ceff87f030200b054282b0c026601017cbc2a53)
                (.leaf 0x26601017cbc5a5301c0d0608014598f0121c0d8684058cd092451011c84ba7f)))
            (.node
              (.node
                (.leaf 0x964a2211c8432bf092452411c8431ff08c452210c84310e040201008041fc7f)
                (.leaf 0x8c452208084b1bf08c452208085f9bf096202211c85fb3f092451011c85fa7f))
              (.node
                (.leaf 0x8c452223884c1180ac552a14d1a5097030200b054281b0c0308c0b054284a84)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x2634100cc6453ca030310b054281a8402612180401e020901c0d060bc141902)
                (.leaf 0x92455991c84ca3f08c45220808451bf0ac452211d64c8bf030b10b05428c2cb))
              (.node
                (.leaf 0x1c0d0620814b10f0ac452211d024095030200b05428130c026601017cbc1253)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x8c693419ccc510e0ac653218cc45054030610b054281acb026601017cbc0253)
                (.leaf 0x92451011c84ca7f0ac452211c40c8ff030200b05428c30c092451011c84c27f))
              (.node
                (.leaf 0x26124f0401e620901c2813a744a61470121c0d869386085026601017cbc2253)
                (.leaf 0x0)))))
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x1c28138984a0147012080381848104101223110844033460301f0b054282a84)
                (.leaf 0x1c2813ab44a49470121c0d8695848850302055aa952430c030a80b054289acc))
              (.node
                (.leaf 0x96202211c85fc3f0967d2211c8432ff092451011c85fbff092453e11c84323f)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0xac552a14ca44050030510b0542812cb02612280401e12090304f0b054283a84)
                (.leaf 0x26125e8401e59c301c0d062f01459020120803819765841096202211c849b3f))
              (.node
                (.leaf 0x8c452225884d93f0ac452211d2ad87f096942211c84cabf092454991c84c9ff)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x26121e8401e09c301c0d060f01409020121c0d8684000cd030201d8e872640c)
                (.leaf 0x96202211c84533f092455d11c84b9ff08c45222e484b93f0ac452211d70b87f))
              (.node
                (.leaf 0x96892211c8442d6030880b054289a8b092454391c84423f01c0d06218149907)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x2612398401e61c301c0d061c81461020120803818e26041030200b05428030c)
                (.leaf 0x121c0d869825885092456011c84ba3f08c45222fc84b97f0ac452211d7cb8bf))
              (.node
                (.leaf 0x8c452228885f97f096a12211c85faff092455011c85fa3f08c45220808431bf)
                (.leaf 0x0))))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x26120f0401e29c301c0d060741429020121c0d868320085030170b054280284)
                (.leaf 0x92451011c84427f01c2813a9c4a994f0121c0d8694c988d096a52211c84b2ff))
              (.node
                (.leaf 0x8c45221ec85f93f08c452208085fbbf0967a2211c85fabf092453c91c85f9ff)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x2612270401e39c301c0d0608014018f01208038189a38410121c0d868981085)
                (.leaf 0x8c45220808499bf0ac452211c4098ff096202211c84b33f092451011c84b27f))
              (.node
                (.leaf 0x1c2d162485651480ac452211d22c87f096902211c84c29a092454791c84c1d9)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x30380b0542802cb026121b8401e21c301c0d060d814210201208038186a2041)
                (.leaf 0x92455b91c84da3f08c45222d884d97f0ac452211d6ad8bf096b42211c84caff))
              (.node
                (.leaf 0x1208038190a98450ac452211c41fb7f030840b05428b28c02612418401eb1d3)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x2612380401e220901c28139bc4a21470121c0d868dc20850966d361acd452bf)
                (.leaf 0x92451011c84da7f08c452208084d9bf0ac452211c40d8ff096202211c84cb3f))
              (.node
                (.leaf 0xac452211d3ff8bf030200b054280b0c026601017cbc0a5301c0d0608014098f)
                (.leaf 0x0)))))
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x1208038185c184101c2d160805643880302a0b05428128402612148401e11c3)
                (.leaf 0x2612580401ec21308c45222bc84c15b0ac452211c4050ff030ae0b054284acb))
              (.node
                (.leaf 0x30800b054283acb026123f8401e3a090121c0d868fc38850121c0d8684010cd)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x1c28139744a19470121c0d868b818850305b1d8e87242920265a2c960ae41d1)
                (.leaf 0x1c0d0608014c18f030200b054284b0c01c0d0608014498f0121c0d8684048cd))
              (.node
                (.leaf 0x1c0d0608014218f0121c0d8684020cd0969b4d2653052ff092454b91c84d9ff)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x30410b054282acb02612200401e2a0901c28138fc4a29470303e0b054280a84)
                (.leaf 0xac452211c41f8ff026601017cbc625301c0d0608014618f0121c0d8684060cd))
              (.node
                (.leaf 0x1c0d0622c144902012080381914484101c0d0608014198f0121c0d8684018cd)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x1c0d0608014298f030760b054280acb026123a8401e0a0901c28139d04a0947)
                (.leaf 0x8c452208084b9bf0ac452211c40b8ff02612618401e5a0901c2813b084a5947))
              (.node
                (.leaf 0x26601017cbc3a530121c0d8684038cd096202211c84333f092451011c84327f)
                (.leaf 0x0))))))

theorem splitStep_7_iff (w : List AugSym) :
    splitStepCompactDFA_7.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      ValidPlus w ∧
        splitStepCompactDFA_6.acceptsNat ((audioactivePlus w).map fun c ↦ c.toFin.val) = true := by
  exact mealyCert_7.sound splitStepCompactDFA_7 splitStepCompactDFA_6 rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) w

private def mealyCert_8 : MealyStepCert where
  numStates := 187
  checkDepth := 8
  treeDepth := 6
  tree :=
    .node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x2612088401e01c301c0d0602c14010201208038180a00410000401808020000)
                (.leaf 0x92455091c84aa3f08c452228084a97f01208038184040cd030200b054283b0c))
              (.node
                (.leaf 0x1c2d161e05631480ac452211ceff87f030200b054282b0c026601017cbc2a53)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x964a2211c8432bf092452411c8431ff08c452210c84310e040201008041fc7f)
                (.leaf 0xac452211c4098ff096202211c84ab3f092451011c84aa7f08c452208084a9bf))
              (.node
                (.leaf 0x8c452223884b9170ac452211d1a50bf030200b054281b0c0308c0b054284a84)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x2634100cc6453ca030310b054281a8402612180401e020901c0d060bc141902)
                (.leaf 0x92455811c84c23f08c45220808451bf0ac452211d5ec0bf030ae0b05428bacb))
              (.node
                (.leaf 0x1c0d0620814a90f0ac452211d024095030200b05428130c026601017cbc1253)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x8c693419ccc510e0ac653218cc45054030610b054281acb026601017cbc0253)
                (.leaf 0x8c452208084d1bf0ac452211c40d0ff096202211c84c33f092451011c84c27f))
              (.node
                (.leaf 0x26124d8401e620901c2813a684a61470121c0d869326085026601017cbc2253)
                (.leaf 0x0)))))
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x1c28138984a0147012080381848104101223110844033460301f0b054282a84)
                (.leaf 0x1c2813aa84a49470121c0d869524885030205429d4c430c030a50b054289acc))
              (.node
                (.leaf 0x96202211c85fc3f0967d2211c8432ff092451011c85fbff092453e11c84323f)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0xac552a14ca44050030510b0542812cb02612280401e12090304f0b054283a84)
                (.leaf 0x30200b054284b0c01c0d0608014498f0121c0d8684048cd026125b8401e59c3))
              (.node
                (.leaf 0x8c452225884d13f0ac452211d2ad07f096942211c84c2bf092454991c84c1ff)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x26121e8401e09c301c0d060f01409020121c0d8684000cd030201d8e872640c)
                (.leaf 0x26601017cbc625301c0d0608014618f0121c0d8684060cd096202211c84533f))
              (.node
                (.leaf 0x96892211c8442d6030880b054289a8b092454391c84423f01c0d06218149907)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x2612398401e61c301c0d061c81461020120803818e26041030200b05428030c)
                (.leaf 0x26601017cbc5a5301c0d0608014598f0121c0d8684058cd))
              (.node
                (.leaf 0x8c452227c85f97f0969e2211c85faff092454e91c85fa3f08c45220808431bf)
                (.leaf 0x0))))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x26120f0401e29c301c0d060741429020121c0d868320085030170b054280284)
                (.leaf 0x92451011c84427f01c2813a904a994f0121c0d86946988d096a22211c84aaff))
              (.node
                (.leaf 0x8c45221ec85f93f08c452208085fbbf0967a2211c85fabf092453c91c85f9ff)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x2612270401e39c301c0d0608014018f01208038189a38410121c0d868981085)
                (.leaf 0x1c0d062d814590201208038196a5841096202211c849b3f08c45220808499bf))
              (.node
                (.leaf 0x1c2d162485651480ac452211d22c07f096902211c84ba99092454791c84b9d8)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x30380b0542802cb026121b8401e21c301c0d060d814210201208038186a2041)
                (.leaf 0x92455a11c84d23f08c45222cc84d17f0ac452211d64d0bf096b12211c84c2ff))
              (.node
                (.leaf 0x1208038190a98450ac452211c41fb7f030840b05428aa8c02612418401ea9d3)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x2612380401e220901c28139bc4a21470121c0d868dc20850966d361acd452bf)
                (.leaf 0x26125d0401e5a0901c2813ae44a59470121c0d869705885092451011c84d27f))
              (.node
                (.leaf 0xac452211d39f8bf030200b054280b0c026601017cbc0a5301c0d0608014098f)
                (.leaf 0x0)))))
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x1208038185c184101c2d160805643880302a0b05428128402612148401e11c3)
                (.leaf 0x2612568401eba1308c45222b084b95a0ac452211c4050ff030ab0b054284acb))
              (.node
                (.leaf 0x30800b054283acb026123f8401e3a090121c0d868fc38850121c0d8684010cd)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x1c28139744a19470121c0d868b818850305b1d8e87242920265a2c960ae41d1)
                (.leaf 0xac452211c40c0ff030200b05428bb0c092451011c84ba7f01c0d0608014b98f))
              (.node
                (.leaf 0x1c0d0608014218f0121c0d8684020cd096982211c8452ff092454b91c84d1ff)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x30410b054282acb02612200401e2a0901c28138fc4a29470303e0b054280a84)
                (.leaf 0x8c452208085f9bf096202211c85fb3f092451011c85fa7f0ac452211c41f8ff))
              (.node
                (.leaf 0x1c0d0622c144902012080381914484101c0d0608014198f0121c0d8684018cd)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x1c0d0608014298f030760b054280acb026123a8401e0a0901c28139d04a0947)
                (.leaf 0x0))
              (.node
                (.leaf 0x26601017cbc3a530121c0d8684038cd096202211c84333f092451011c84327f)
                (.leaf 0x0))))))

theorem splitStep_8_iff (w : List AugSym) :
    splitStepCompactDFA_8.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      ValidPlus w ∧
        splitStepCompactDFA_7.acceptsNat ((audioactivePlus w).map fun c ↦ c.toFin.val) = true := by
  exact mealyCert_8.sound splitStepCompactDFA_8 splitStepCompactDFA_7 rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) w

private def mealyCert_9 : MealyStepCert where
  numStates := 178
  checkDepth := 8
  treeDepth := 6
  tree :=
    .node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x2612088401e01c701c0d0602c14010401208038180a00410000401808020000)
                (.leaf 0x1c2813a784a99460121c0d8693a98830969c2211c84aaff092454d91c84aa3f))
              (.node
                (.leaf 0x1c2d161d456314f0ac452211ce9f87f030200b054282b0c026601017cbc2a49)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x964a2211c8432bf092452411c8431ff08c452210c84310e040201008041fc7f)
                (.leaf 0x121c0d8684048c302612570401e59c701c0d062b41459040120803819585841))
              (.node
                (.leaf 0xac452211d16b87f0ac452211d1450bf030200b054281b0c030890b054284a8a)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x2634100cc6453cd030310b054281a8a02612180401e020801c0d060bc141904)
                (.leaf 0x121c0d8684060c3096202211c84533f092455591c84ca3f08c45222a884c97f))
              (.node
                (.leaf 0x1c0d061fc14a9060ac452211cfc4091030200b05428130c026601017cbc1249)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x8c6632990c6510e0ac452211cc4507f030610b054281acb026601017cbc0249)
                (.leaf 0x26601017cbc5a4901c0d06080145986))
              (.node
                (.leaf 0x30200b054280b0c026601017cbc0a4901c0d06080140986026124a8401e6208)
                (.leaf 0x0)))))
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x1c28138984a01450120803818481041012231108440334d0301f0b054282a8a)
                (.leaf 0xac452211d4cb8bf0ac452211c4050ff030a50b054284acb01c2813a904a4945))
              (.node
                (.leaf 0x96202211c85fc3f0967a2211c8432ff092451011c85fbff092453c91c84323f)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0xac552a14ca44050030510b0542812cb02612280401e12080304f0b054283a8a)
                (.leaf 0x92451011c84ca7f08c452208084c9bf0ac452211c40c8ff096202211c84bb3f))
              (.node
                (.leaf 0x121c0d8684020c3096922211c8452ff092454891c84c9ff08c452224084c93f)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x26121e8401e09c701c0d060f01409040121c0d8684000c3030201d8e872640c)
                (.leaf 0x92451011c84aa7f08c452208084a9bf08c452208085f9bf096202211c85fb3f))
              (.node
                (.leaf 0x96862211c8442d4030850b054289a8b092454211c84423f01c0d0620c149905)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x2612380401e61c701c0d061bc1461040120803818dc6041030200b05428030c)
                (.leaf 0x0))
              (.node
                (.leaf 0x121c0d8684038c3096202211c84333f092451011c84327f08c452226485f97f)
                (.leaf 0x0))))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x26120f0401e29c701c0d060741429040121c0d868320082030170b05428028a)
                (.leaf 0x121c0d869464882030205128540430c0309f0b054289acc092451011c84427f))
              (.node
                (.leaf 0x8c45221e085f93f08c452208085fbbf096772211c85fabf092453b11c85f9ff)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x2612270401e39c701c0d0608014018601208038189a38410121c0d868981082)
                (.leaf 0x92451011c84ba7f0ac452211c40b8ff030200b054284b0c01c0d06080144986))
              (.node
                (.leaf 0xac452211d1ec87f0968e2211c84babf092454691c84b9ff01c2d1623056514f)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x30380b0542802cb026121b8401e21c701c0d060d814210401208038186a2041)
                (.leaf 0x92451011c85fa7f0ac452211c41f8ff026601017cbc624901c0d06080146186))
              (.node
                (.leaf 0x1208038190498420ac452211c41fb7f030810b05428aa8c02612400401ea9c9)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x2612368401e220801c28139b04a21450121c0d868d620820966a349a0ce52bf)
                (.leaf 0x0))
              (.node
                (.leaf 0x96982211c85faff092454b91c85fa3f08c45220808431bf0ac452211d2df8bf)
                (.leaf 0x0)))))
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x1208038185c184101c2d1608056438f0302a0b05428128a02612148401e11c7)
                (.leaf 0xac452211d52c8bf096a82211c84baff092455391c84ba3f08c45220808451bf))
              (.node
                (.leaf 0x307d0b054283acb026123e0401e3a080121c0d868f638820121c0d8684010c3)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x1c28139744a19450121c0d868b818820305b1d8e87242930265a2c960ae41d2)
                (.leaf 0x121c0d8684058c302612588401e5a0801c2813ac04a59450121c0d8695e5882))
              (.node
                (.leaf 0x1c2813a504a61450121c0d869266082026601017cbc224901c0d06080142186)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x30410b054282acb02612200401e2a0801c28138fc4a29450303e0b054280a8a)
                (.leaf 0x96202211c849b3f08c45220808499bf0ac452211c4098ff096202211c84ab3f))
              (.node
                (.leaf 0x1c0d0622014490401208038190e484101c0d060801419860121c0d8684018c3)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x1c0d06080142986030730b054280acb02612390401e0a0801c28139c44a0945)
                (.leaf 0x0))
              (.node
                (.leaf 0x8c452226884a97f01208038184040c3030200b054283b0c026601017cbc3a49)
                (.leaf 0x0))))))

theorem splitStep_9_iff (w : List AugSym) :
    splittingCompactDFA.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      ValidPlus w ∧
        splitStepCompactDFA_8.acceptsNat ((audioactivePlus w).map fun c ↦ c.toFin.val) = true := by
  exact mealyCert_9.sound splittingCompactDFA splitStepCompactDFA_8 rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) w

private def mealyCert_fix : MealyStepCert where
  numStates := 154
  checkDepth := 8
  treeDepth := 6
  tree :=
    .node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x2612088401e01c701c0d0602c14010401208038180a00410000401808020000)
                (.leaf 0x265e10174b8624901c0d060801461860121c0d8684060c30a843211144068ff))
              (.node
                (.leaf 0x926d2111481fabf08e433611481f9ff01c2d161ac56694f0a84321114d5f87f)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x924821114806abf08e43231148069ff088432110480690e040201008041fc7f)
                (.leaf 0x0))
              (.node
                (.leaf 0x265e10174b8524901c0d060801451860121c0d8684050c30a843211150068bf)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x262310084646bcd030310b054283a8a02612180401e020801c0d060bc143904)
                (.leaf 0x30200b05428430c01c0d060801441860121c0d8684040c3026124b0401e59c7))
              (.node
                (.leaf 0x30770b054288a8c026123b0401e89c901c0d061d41489060a84321114e87891)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x121c0d868c250820a84321114c0687f0305f0b054283acb0265e10174b80249)
                (.leaf 0x0))
              (.node
                (.leaf 0x30200b054282b0c0265e10174b82a490121c0d8684028c30922021114806b3f)
                (.leaf 0x0)))))
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x1c28138984a014501208038184820410122311084406b4d0301f0b05428128a)
                (.leaf 0xa843211144048ff0922021114808b3f08e4310114808a7f08843210808089bf))
              (.node
                (.leaf 0x121c0d868e228820121c0d8684020c3092202111481fc3f0927021114806aff)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0xa85329144a078500304f0b0542822cb02612270401e22080304d0b054282a8a)
                (.leaf 0x0))
              (.node
                (.leaf 0x8843210808069bf0a8432111509f8bf030200b054280b0c0265e10174b80a49)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x26121d8401e09c701c0d060e81409040121c0d8684000c3030201c8e06e640c)
                (.leaf 0x265e10174b85a4901c0d06080145986))
              (.node
                (.leaf 0x1c0d060801439860121c0d8684038c30927c21114807ad40307b0b054284a8b)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x2612340401e0a0801c281399c4a094502612330401e61c701c0d06194146104)
                (.leaf 0x0))
              (.node
                (.leaf 0x308d0b054284acc08e4310114807a7f01c2813a304a49460121c0d869164883)
                (.leaf 0x0))))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x26120f0401e11c701c0d060741411040121c0d868320082030170b05428028a)
                (.leaf 0x88432108081f9bf092202111481fb3f08e431011481fa7f0a8432111441f8ff))
              (.node
                (.leaf 0x8e431011481fbff08e4337914806a3f08843211b881f93f088432108081fbbf)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x2612260401e29c701c0d0608014018601208038189628410121c0d868942082)
                (.leaf 0x0))
              (.node
                (.leaf 0x1c0d0608014098602612418401e620801c2813a084a61450121c0d869026082)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x30360b0542802cb026121a8401e51c701c0d060d01451040120803818665041)
                (.leaf 0x121c0d8684058c3026124c8401e5a0801c2813a604a59450121c0d8692e5882))
              (.node
                (.leaf 0x8e433d114807a3f01c0d061e41449050120803818f048420a8432111441fb7f)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x120803818c86041030200b05428030c02612318401e520801c28139884a5145)
                (.leaf 0x0))
              (.node
                (.leaf 0x928a21114808aff08e4344914808a3f088432122080897f01208038184078c3)
                (.leaf 0x0)))))
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x1208038185c384101c2d16080567b8f0302a0b05428228a02612148401e21c7)
                (.leaf 0x1c0d0625414590401208038192858410922021114804b3f08843210808049bf))
              (.node
                (.leaf 0x30200b05428230c0265e10174b82249030730b054282acb02612390401e2a08)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x1c281396c4a39450121c0d868b43882030591c8e06e7a93026582b958aa79d2)
                (.leaf 0x0))
              (.node
                (.leaf 0x8e4310114806a7f088432121c81f97f092862111481faff08e434291481fa3f)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x303f0b0542812cb026121f0401e120801c28138f44a11450303c0b054280a8a)
                (.leaf 0x0))
              (.node
                (.leaf 0x30200b054283b0c0307f0b05428428a01c0d061f81441040120803818fa4041)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x30200b05428130c0265e10174b8124901c0d06080141186030690b054280acb)
                (.leaf 0x0))
              (.node
                (.leaf 0x30930b0542842cb01c2813a484a41450121c0d869224082030204823d1c7b0c)
                (.leaf 0x0))))))

theorem splitting_fix_iff (w : List AugSym) :
    splittingCompactDFA.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      ValidPlus w ∧
        splittingCompactDFA.acceptsNat ((audioactivePlus w).map fun c ↦ c.toFin.val) = true := by
  exact mealyCert_fix.sound splittingCompactDFA splittingCompactDFA rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) w

end

end Papers.arxiv_2409_20341

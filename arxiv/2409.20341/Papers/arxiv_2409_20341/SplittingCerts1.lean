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

public import Papers.arxiv_2409_20341.CertEngine

/-!
# Splitting Theorem Certificates (Steps 1–5)

Bit-packed minimal DFAs for `L_in(Audio_+^n)` (`n = 1, ..., 5`, Table 1 of
`arXiv:2409.20341`) and kernel-checked `MealyStepCert` bisimulation proofs.
-/

namespace Papers.arxiv_2409_20341

public section

/-- 1-state sink DFA over `AugSym`. -/
@[expose] def sinkAugCompactDFA : CompactDFA where
  alphabetSize := 5
  numStates := 1
  start := 0
  deadCode := 63
  transDepth := 0
  transShift := 3
  transSlotMask := 7
  stateBits := 6
  stateMask := 63
  transTree :=
    .leaf 0x0
  acceptDepth := 0
  acceptTree :=
    .leaf 0x1

/-- Minimal DFA for `L_in(Audio_+^1)` (13 states, Table 1). -/
@[expose] def splitStepCompactDFA_1 : CompactDFA where
  alphabetSize := 5
  numStates := 13
  start := 0
  deadCode := 63
  transDepth := 1
  transShift := 3
  transSlotMask := 7
  stateBits := 6
  stateMask := 63
  transTree :=
    .node
      (.leaf 0x24a204046287fc118a1c60462871410ca1c4fc32871030ca1c4080287101)
      (.leaf 0xcfc710130c1c404c2c710124afc4049289101)
  acceptDepth := 0
  acceptTree :=
    .leaf 0x1fff

/-- Minimal DFA for `L_in(Audio_+^2)` (25 states, Table 1). -/
@[expose] def splitStepCompactDFA_2 : CompactDFA where
  alphabetSize := 5
  numStates := 25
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
        (.leaf 0x2040d104640f3bf1840c234c2c30812842420481031c11840c2140103081)
        (.leaf 0xfff57ffffffffcd284fc204c6030812845c20461030962040ff07f2fffff))
      (.node
        (.leaf 0xfff27fffffff1ff1840c2fccfc308130c0c204a2ff1c5284542048513fd2)
        (.leaf 0x3f33ffff))
  acceptDepth := 0
  acceptTree :=
    .leaf 0x3e3fff

/-- Minimal DFA for `L_in(Audio_+^3)` (37 states, Table 1). -/
@[expose] def splitStepCompactDFA_3 : CompactDFA where
  alphabetSize := 5
  numStates := 37
  start := 0
  deadCode := 63
  transDepth := 3
  transShift := 3
  transSlotMask := 7
  stateBits := 6
  stateMask := 63
  transTree :=
    .node
      (.node
        (.node
          (.leaf 0x2040d0046fcf3bf1840c234c2c30812842420481031c11840c2140103081)
          (.leaf 0x3f6bffffffffcefffffffd82845c2046103098))
        (.node
          (.leaf 0xfff53ffc810378119d71b34a13f08131a0c204a119081fcc510608103fc1)
          (.leaf 0x0)))
      (.node
        (.node (.leaf 0xfff5ffffffff43f1840c2fccfc308130c0c204a2ff5952845020484d2fd1) (.leaf 0x0))
        (.node
          (.leaf 0xfe4fe38884e1fe0fcbfffffffc9fffffffc7fff33fffffff7fffffffffcd)
          (.leaf 0x0)))
  acceptDepth := 0
  acceptTree :=
    .leaf 0x3407d3fff

/-- Minimal DFA for `L_in(Audio_+^4)` (40 states, Table 1). -/
@[expose] def splitStepCompactDFA_4 : CompactDFA where
  alphabetSize := 5
  numStates := 40
  start := 0
  deadCode := 63
  transDepth := 3
  transShift := 3
  transSlotMask := 7
  stateBits := 6
  stateMask := 63
  transTree :=
    .node
      (.node
        (.node
          (.leaf 0x2040d0046fcf3bf1840c234c2c30812842420481031c11840c2140103081)
          (.leaf 0xffffd0fff5fffffffffe7fffffffda28464207f9bf9642847c204610309a))
        (.node
          (.leaf 0xfccffffff5df79a19d71b34a13f0813170c204a2ff1c5fcc510688103fc1)
          (.leaf 0x0)))
      (.node
        (.node (.leaf 0xfff67fffffff63f1840c2fccfc308130c0c204a5ff5952845020484d2fd1) (.leaf 0x0))
        (.node
          (.leaf 0xfff53ffc84e3fd1fcbfffffffc9fffffffc7fffffffcdfff8bffc84e1fe0)
          (.leaf 0x0)))
  acceptDepth := 0
  acceptTree :=
    .leaf 0xb413d3fff

/-- Minimal DFA for `L_in(Audio_+^5)` (37 states, Table 1). -/
@[expose] def splitStepCompactDFA_5 : CompactDFA where
  alphabetSize := 5
  numStates := 37
  start := 0
  deadCode := 63
  transDepth := 3
  transShift := 3
  transSlotMask := 7
  stateBits := 6
  stateMask := 63
  transTree :=
    .node
      (.node
        (.node
          (.leaf 0x2040cf046fff3bf1840c234c2c30812842420481031c11840c2140103081)
          (.leaf 0x3ffff3fffd8fffffffff93fffffff5ff8ff8a1))
        (.node
          (.leaf 0xffffff34849efd0fd87485c671b699284fc204c60308128bfc717f3133d7)
          (.leaf 0x0)))
      (.node
        (.node (.leaf 0x2040ff07ffff5bf1840c2fccfc308130c0c204afff5542844c2048491fd0) (.leaf 0x0))
        (.node
          (.leaf 0xfff83ffca11f081fff4fffff2ffffffff27fffffff1fffcc4cffff33ffff)
          (.leaf 0x0)))
  acceptDepth := 0
  acceptTree :=
    .leaf 0x405ebfff

private def mealyCert_1 : MealyStepCert where
  numStates := 18
  checkDepth := 5
  treeDepth := 3
  tree :=
    .node
      (.node
        (.node
          (.leaf 0x1404048080201c7010040181c02010400c04018080a00410000401808020000)
          (.leaf 0x180e0180802030c0140407008020249))
        (.node
          (.leaf 0x1811018080202cb01404070080203c901404080080202080100401838020386)
          (.leaf 0x0)))
      (.node
        (.node
          (.leaf 0x10040183c02014500c04018081c034300c04018081a00820180b0180802028a)
          (.leaf 0x0))
        (.node
          (.leaf 0x10040183802018601c0e070381dfc7f00c04018081c00c30180e0180802040c)
          (.leaf 0x0)))

theorem splitStep_1_iff (w : List AugSym) :
    splitStepCompactDFA_1.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      ValidPlus w ∧
        sinkAugCompactDFA.acceptsNat ((audioactivePlus w).map fun c ↦ c.toFin.val) = true := by
  exact mealyCert_1.sound splitStepCompactDFA_1 sinkAugCompactDFA rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) w

private def mealyCert_2 : MealyStepCert where
  numStates := 133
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
                (.leaf 0x1c0d060801441910121c0d8684040cd08c452208085f9bf096202211c85fb3f))
              (.node
                (.leaf 0x1c28139a44a19470d0452211ccff87f030200b05428130c0265910160ae1255)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x964a2211c841a90092452411c8419cf08c452210c84190e040201008041fc7f)
                (.leaf 0x0))
              (.node
                (.leaf 0x26123e8401e620901c28139f04a61470121c0d868f660850265910160ae5255)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x2634100cc644bca030310b054283a8402612180401e020901c0d060bc143902)
                (.leaf 0x0))
              (.node
                (.leaf 0x92453991c8432170d0452211ce43096030200b05428230c0265910160ae2255)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x1c0d061701449070120803818b648450305a0b054283acb0265910160ae0255)
                (.leaf 0x0))
              (.node
                (.leaf 0x265910160ae32550121c0d8684030cd030200b054282b0c0265910160ae2a55)
                (.leaf 0x0)))))
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x1c28138984a014701208038184820410122311084401b460301f0b054281284)
                (.leaf 0x0))
              (.node
                (.leaf 0x96202211c85fc3f0306e0b054281acb092451011c85fbff02612368401e1a09)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x120803818a43052030510b0542822cb02612280401e22090304f0b054282a84)
                (.leaf 0x0))
              (.node
                (.leaf 0x96802211c85faff092453f91c85fa3f01c0d060801419910d0452211c41fb7f)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x26121e8401e09c301c0d060f01409020121c0d8684000cd030201d8e872640c)
                (.leaf 0x0))
              (.node
                (.leaf 0x121c0d868f0488d030200b054283b0c030770b05428428401c0d061d8144102)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x2612318401e61c301c0d061881461020120803818c26041030200b05428030c)
                (.leaf 0x0))
              (.node
                (.leaf 0x121c0d8684060cd096202211c844b3f08c45220808449bf0d0452211c4048ff)
                (.leaf 0x0))))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x26120f0401e11c301c0d060741411020121c0d868320085030170b054280284)
                (.leaf 0x30200b05428430c))
              (.node
                (.leaf 0x8c45221b085f93f08c452208085fbbf0966b2211c85fabf092453511c85f9ff)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x2612270401e29c301c0d0608014019101208038189a28410121c0d868982085)
                (.leaf 0x0))
              (.node
                (.leaf 0xd0452211cfdf8bf030200b054280b0c0265910160ae0a5501c0d06080140991)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x30380b0542802cb026121b8401e51c301c0d060d814510201208038186a5041)
                (.leaf 0x0))
              (.node
                (.leaf 0x120803818ea404101c0d060801439910121c0d8684038cd096742211c8432d8)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x2612300401e520901c281397c4a51470121c0d868bc50850305d0b054284a8b)
                (.leaf 0x0))
              (.node
                (.leaf 0x30840b0542842cb01c2813a0c4a41470121c0d869044085030200b05428330c)
                (.leaf 0x0)))))
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x1208038185c384101c2d160805633880302a0b05428228402612148401e21c3)
                (.leaf 0x0))
              (.node
                (.leaf 0x30710b054282acb02612380401e2a090121c0d868de28850121c0d8684020cd)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x1c28139584a39470121c0d868aa3885030540b05428329402612298401e31d3)
                (.leaf 0x0))
              (.node
                (.leaf 0x121c0d8684028cd030200b054281b0c0265910160ae1a5508c452220485f97f)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x30410b0542812cb02612200401e120901c28138fc4a11470303e0b054280a84)
                (.leaf 0x0))
              (.node
                (.leaf 0x1c0d060801451910121c0d8684050cd0307a0b054284acc01c28139e44a4951)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x1c0d06080141191030660b054280acb02612328401e0a0901c28139904a0947)
                (.leaf 0x0))
              (.node
                (.leaf 0x92451011c85fa7f0d0452211c41f8ff0265910160ae625501c0d06080146191)
                (.leaf 0x0))))))

theorem splitStep_2_iff (w : List AugSym) :
    splitStepCompactDFA_2.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      ValidPlus w ∧
        splitStepCompactDFA_1.acceptsNat ((audioactivePlus w).map fun c ↦ c.toFin.val) = true := by
  exact mealyCert_2.sound splitStepCompactDFA_2 splitStepCompactDFA_1 rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) w

private def mealyCert_3 : MealyStepCert where
  numStates := 169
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
                (.leaf 0x26124d8401e6a0901c2813a684a69470ac452211c4050ff030990b054284acb))
              (.node
                (.leaf 0x1c28139bc4a31500ac452211cddf87f030200b054282b0c0265d10170b62a54)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x964a2211c8432bf092452411c8431cf08c452210c84310e040201008041fc7f)
                (.leaf 0x121c0d8684088cd096a82211c84bada08c452229c84b94e0ac452211d4cb898))
              (.node
                (.leaf 0x1c8843a190a515e096842211c846a9d092454191c8469dc08c452220884691b)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x2634100cc6453ca030310b054281a8402612180401e020901c0d060bc141902)
                (.leaf 0x96202211c84b33f092451011c84b27f08c452208084b1bf08c452208085f9bf))
              (.node
                (.leaf 0x1c0d061e414b1100ac452211cf04098030200b05428130c0265d10170b61254)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x1c0d0618c1451160126230980be50550305e0b054281acb0265d10170b60254)
                (.leaf 0x0))
              (.node
                (.leaf 0x265d10170b6325408c452224085f97f0968f2211c85faff092454711c85fa3f)
                (.leaf 0x0)))))
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x1c28138984a0147012080381848104101223110844033460301f0b054282a84)
                (.leaf 0x1c0d060801461900121c0d8684060cd096202211c84533f0309f0b054288a93))
              (.node
                (.leaf 0x96202211c85fc3f096742211c8432ff092451011c85fbff092453991c843217)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0xac552a14ca44051030510b0542812cb02612280401e12090304f0b054283a84)
                (.leaf 0x30200b05428bb0c))
              (.node
                (.leaf 0x1c0d0608014099002612460401e620901c2813a2c4a61470121c0d869146085)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x26121e8401e09c301c0d060f01409020121c0d8684000cd030201d8e872640c)
                (.leaf 0x265d10170b66a5401c0d06080146990030200b054284b0c01c0d06080144990))
              (.node
                (.leaf 0x120803818fc484101c0d060801419900121c0d8684018cd0967d2211c8442da)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x2612350401e61c301c0d061a41461020120803818d06041030200b05428030c)
                (.leaf 0x0))
              (.node
                (.leaf 0x96932211c84b2ff092454911c84b23f08c452224484b17f0121c0d8684040cd)
                (.leaf 0x0))))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x26120f0401e29c301c0d060741429020121c0d868320085030170b054280284)
                (.leaf 0x26124f0401e89e108c45220808451bf01208038193a88600309c0b054286acb))
              (.node
                (.leaf 0x8c45221c885f93f08c452208085fbbf096712211c85fabf092453811c85f9ff)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x2612270401e39c301c0d0608014019001208038189a38410121c0d868981085)
                (.leaf 0x1c0d0608014b9900121c0d86840b8cd030200b054288b0c0265d10170b68a54))
              (.node
                (.leaf 0x265d10170b6225401c0d060801421900121c0d8684020cd030890b0542852cc)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x30380b0542802cb026121b8401e21c301c0d060d814210201208038186a2041)
                (.leaf 0x121c0d8684048cd096a22211c84baa408c452228484b9230ac452211d40b862))
              (.node
                (.leaf 0x92453e11c8442190ac452211c41fb7f0307b0b05428b28c026123d0401eb1d4)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x2612338401e220901c28139984a21470121c0d868ca2085030640b05428528b)
                (.leaf 0x0))
              (.node
                (.leaf 0x30200b054283b0c0265d10170b63a540121c0d8684038cd096202211c84333f)
                (.leaf 0x0)))))
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x1208038185c184101c2d160805643880302a0b05428128402612148401e11c3)
                (.leaf 0x96202211c85fb3f092451011c85fa7f0ac452211c41f8ff0265d10170b66254))
              (.node
                (.leaf 0x30770b054283acb026123b0401e3a090121c0d868ea38850121c0d8684010cd)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x1c28139684a19470121c0d868b21885030580b054284293026122b8401e41d2)
                (.leaf 0x0))
              (.node
                (.leaf 0x8c45220808431bf0ac452211d1bf8bf030200b054280b0c0265d10170b60a54)
                (.leaf 0x0))))
          (.node
            (.node
              (.node
                (.leaf 0x30410b054282acb02612200401e2a0901c28138fc4a29470303e0b054280a84)
                (.leaf 0x96a52211c848ada092455211c848a170ac452211d468898030200b054286b0c))
              (.node
                (.leaf 0x121c0d86902508d030200b054281b0c030800b054284a8401c0d061fc144902)
                (.leaf 0x0)))
            (.node
              (.node
                (.leaf 0x1c0d060801429900306d0b054280acb02612360401e0a0901c28139ac4a0947)
                (.leaf 0x0))
              (.node
                (.leaf 0x1c2813a604a49470121c0d8692e4885030200b05428430c092961025528425f)
                (.leaf 0x0))))))

theorem splitStep_3_iff (w : List AugSym) :
    splitStepCompactDFA_3.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      ValidPlus w ∧
        splitStepCompactDFA_2.acceptsNat ((audioactivePlus w).map fun c ↦ c.toFin.val) = true := by
  exact mealyCert_3.sound splitStepCompactDFA_3 splitStepCompactDFA_2 rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) w

private def mealyCert_4 : MealyStepCert where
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
                (.leaf 0x30200b054283b0c026601017cbc3a540121c0d8684038cd096202211c84333f))
              (.node
                (.leaf 0x1c7b3d1e4f031580ac452211ceff87f030200b054282b0c026601017cbc2a54)
                (.leaf 0x92451011c84ea7f08c452208084e9bf0ac452211c40e8ff096202211c84db3f)))
            (.node
              (.node
                (.leaf 0x964a2211c8432bf092452411c8431cf08c452210c84310e040201008041fc7f)
                (.leaf 0xac452211d88809a0ac452211c41f8ff026601017cbc625401c0d06080146190))
              (.node
                (.leaf 0x8c452224484691b0121c0d86920508d030200b054281b0c0308f0b054284a84)
                (.leaf 0x92457611c851a3f0ac452211dd718bf096ea2211c8512ff092457491c85123f))))
          (.node
            (.node
              (.node
                (.leaf 0x2634100cc6453ca030310b054281a8402612180401e020901c0d060bc141902)
                (.leaf 0x30ba0b054286acb026125c8401e6a0901c2813ae04a69470ac452211c4050ff))
              (.node
                (.leaf 0x1c0d0621414c1100ac452211d08409a030200b05428130c026601017cbc1254)
                (.leaf 0xacd86bb5840c8ff030200b05428bb0c01c0d0608014b9900121c0d86840b8cd)))
            (.node
              (.node
                (.leaf 0x8c693419ccc5116012653218cc45055030610b054281acb026601017cbc0254)
                (.leaf 0x96cc2211c84cabf08c452232c84c93f0ac452211d94c87f08c452208084a1bf))
              (.node
                (.leaf 0x2612508401e620901c2813a804a61470121c0d8693e6085026601017cbc2254)
                (.leaf 0x92451011c85227f)))))
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x1c28138984a0147012080381848104101223110844033460301f0b054282a84)
                (.leaf 0x30b40b05428a2cc092b3102c962427f01c2813ac04aa1500121c0d8695ea08d))
              (.node
                (.leaf 0x96202211c85fc3f096802211c8432ff092451011c85fbff092453f91c843219)
                (.leaf 0x8c452235084c97f0ac452211da6c8bf096d22211c84bad708c452234484b967)))
            (.node
              (.node
                (.leaf 0xac552a14ca44051030510b0542812cb02612280401e12090304f0b054283a84)
                (.leaf 0x96c92211c84baa608c452232084b9250ac452211d8eb86408c452208085f9bf))
              (.node
                (.leaf 0x8c452227084e93f0ac452211d36e87f0969a2211c84da97092454c91c84d9df)
                (.leaf 0xac452211c4118ff096202211c85133f092451011c85127f08c45220808511bf))))
          (.node
            (.node
              (.node
                (.leaf 0x26121e8401e09c301c0d060f01409020121c0d8684000cd030201d8e872640c)
                (.leaf 0xac452211d82e8bf030c00b05428dacc026125f8401eda14030be0b05428f293))
              (.node
                (.leaf 0x968c2211c8442d70308b0b05428a28b092454511c84423f01c0d0622414a107)
                (.leaf 0x96e42211c851abf092457191c8519ff0ac452211dc5187f096e12211c8512bf)))
            (.node
              (.node
                (.leaf 0x2612398401e61c301c0d061c81461020120803818e26041030200b05428030c)
                (.leaf 0xac452211c40d8ff030200b054286b0c026601017cbc6a5401c0d06080146990))
              (.node
                (.leaf 0x30a50b05428829302612520401e81e108c45220808431bf0120803819468060)
                (.leaf 0x0))))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x26120f0401e29c301c0d060741429020121c0d868320085030170b054280284)
                (.leaf 0x96ae2211c84c2ff092455691c84c23f08c45222b084c17f0121c0d8684040cd))
              (.node
                (.leaf 0x8c45221f885f93f08c452208085fbbf0967d2211c85fabf092453e11c85f9ff)
                (.leaf 0xac452211da0b89a030200b05428830c026601017cbc82540121c0d8684080cd)))
            (.node
              (.node
                (.leaf 0x2612270401e39c301c0d0608014019001208038189a38410121c0d868981085)
                (.leaf 0x96202211c85fb3f092451011c85fa7f096c62211c8482d7092456291c84821f))
              (.node
                (.leaf 0x1c984ba592a515e0ac452211d28d85a096932211c846a9d092454911c8469dc)
                (.leaf 0x92457811c85223f08c45223bc85217f0ac452211ddd20bf096ed2211c851aff))))
          (.node
            (.node
              (.node
                (.leaf 0x30380b0542802cb026121b8401e21c301c0d060d814210201208038186a2041)
                (.leaf 0x26125e8401ef1e308c45220808451bf0ac552a14d78f0510121c0d86976d88d))
              (.node
                (.leaf 0x12080381910a0450ac452211c41fb7f030870b05428c28c02612430401ec1d4)
                (.leaf 0x92457011c8511ff08c452237c85113f096206f375b8cb3f08cdb6d081b2c9bf)))
            (.node
              (.node
                (.leaf 0x2612380401e220901c28139bc4a21470121c0d868dc20850966d361acd45297)
                (.leaf 0x30200b054284b0c01c0d060801449900121c0d8684048cd096202211c84a33f))
              (.node
                (.leaf 0xac452211d45f8bf030200b054280b0c026601017cbc0a5401c0d06080140990)
                (.leaf 0x0)))))
        (.node
          (.node
            (.node
              (.node
                (.leaf 0x1208038185c184101c2d160805643880302a0b05428128402612148401e11c3)
                (.leaf 0x30b70b054284acb01c2813ad84a49470121c0d8696a4885030200b05428430c))
              (.node
                (.leaf 0x30830b054283acb02612410401e3a090121c0d8690238850121c0d8684010cd)
                (.leaf 0x30200b05428f30c092ab102a952f2620121c0d86840f0cd096d52211c84caff)))
            (.node
              (.node
                (.leaf 0x1c28139744a19470121c0d868b818850305b1d8e87242930265a2c960ae41d2)
                (.leaf 0xac452211c40a0ff096202211c84c33f092451011c84c27f08c452208084c1bf))
              (.node
                (.leaf 0x1c0d060801421900121c0d8684020cd0309e0b0542852cc092454e91c84e9ff)
                (.leaf 0x8c45220808521bf0ac452211c4120ff096202211c851b3f092451011c851a7f))))
          (.node
            (.node
              (.node
                (.leaf 0x30410b054282acb02612200401e2a0901c28138fc4a29470303e0b054280a84)
                (.leaf 0x121c0d8684060cd096202211c84533f092456191c84ea3f08c452230884e97f))
              (.node
                (.leaf 0x1c0d0623814490201208038191a484101c0d060801419900121c0d8684018cd)
                (.leaf 0x8c45223a085117f092457391c8521ff08c452239885213f0ac452211dcb207f)))
            (.node
              (.node
                (.leaf 0x1c0d06080142990030760b054280acb026123a8401e0a0901c28139d04a0947)
                (.leaf 0x92451011c84da7f096cf2211c84f2d7092456711c84f2190ac452211d9af09a))
              (.node
                (.leaf 0x92ab102a952326208c45222a085f97f096a72211c85faff092455311c85fa3f)
                (.leaf 0x0))))))

theorem splitStep_4_iff (w : List AugSym) :
    splitStepCompactDFA_4.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      ValidPlus w ∧
        splitStepCompactDFA_3.acceptsNat ((audioactivePlus w).map fun c ↦ c.toFin.val) = true := by
  exact mealyCert_4.sound splitStepCompactDFA_4 splitStepCompactDFA_3 rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) w

private def mealyCert_5 : MealyStepCert where
  numStates := 259
  checkDepth := 9
  treeDepth := 7
  tree :=
    .node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node
                  (.leaf 0x2612088401e01c301c0d0602c14010201208038180a00410000401808020000)
                  (.leaf 0x92451011c85327f08c45220808531bf0ac452211c4130ff))
                (.node
                  (.leaf 0x30200b054283b0c026601017cbc3a530121c0d8684038cd096202211c84333f)
                  (.leaf 0x0)))
              (.node
                (.node
                  (.leaf 0x1c7b3d1e4f031560ac452211ceff87f030200b054282b0c026601017cbc2a53)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x96202211c84db3f092451011c84da7f096d52211c84f2d8092456a11c84f23f)
                  (.leaf 0x0))))
            (.node
              (.node
                (.node
                  (.leaf 0x964a2211c8432bf092452411c8431ff08c452210c84310e040201008041fc7f)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x1c0d0608014618f0121c0d8684060cd096202211c84533f092456491c84b9ff)
                  (.leaf 0x0)))
              (.node
                (.node
                  (.leaf 0x8c452224484691a0ac552a14d205099030200b054281b0c0308f0b054284a84)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x8c45223bc84f9640ac452211ddcf897026601017cbc5a5301c0d0608014598f)
                  (.leaf 0x0)))))
          (.node
            (.node
              (.node
                (.node
                  (.leaf 0x2634100cc6453ca030310b054281a8402612180401e020901c0d060bc141902)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x30bd0b054286acb026125e0401e6a0901c2813aec4a69470ac452211c4050ff)
                  (.leaf 0x0)))
              (.node
                (.node
                  (.leaf 0x1c0d0621414d10f0ac452211d084097030200b05428130c026601017cbc1253)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x121c0d86840f0cd02612708401e5a0901c2813b804a59470121c0d869be5885)
                  (.leaf 0x0))))
            (.node
              (.node
                (.node
                  (.leaf 0x8c693419ccc5115012653218cc45054030610b054281acb026601017cbc0253)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x8c452208084a1bf0ac452211c40a0ff096202211c84d33f092451011c84d27f)
                  (.leaf 0x0)))
              (.node
                (.node
                  (.leaf 0x2612520401e620901c2813a8c4a61470121c0d869446085026601017cbc2253)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x96fc2211c8522ff092457d91c85223f08c45223e885217f030200b05428fb0c)
                  (.leaf 0x0))))))
        (.node
          (.node
            (.node
              (.node
                (.node
                  (.leaf 0x1c28138984a0147012080381848104101223110844033460301f0b054282a84)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x30b40b05428a2cc092451011c84427f01c2813acc4aa14f0121c0d86964a08d)
                  (.leaf 0x0)))
              (.node
                (.node
                  (.leaf 0x96202211c85fc3f096802211c8432ff092451011c85fbff092453f91c84323f)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x92db10369b2c2600121c0d86840c0cd092456c11c84ba3f08c452235c84b97f)
                  (.leaf 0x0))))
            (.node
              (.node
                (.node
                  (.leaf 0xac552a14ca44050030510b0542812cb02612280401e12090304f0b054283a84)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x8c452208085f9bf096202211c85fb3f092451011c85fa7f096cc2211c84c2d8)
                  (.leaf 0x0)))
              (.node
                (.node
                  (.leaf 0x8c452227084e93f0ac452211d36e87f0969a2211c84da98092454c91c84d9dd)
                  (.leaf 0x0))
                (.node
                  (.leaf 0xac452211def307f096f62211c852abf092457a91c8529ff0ac452211de9287f)
                  (.leaf 0x0)))))
          (.node
            (.node
              (.node
                (.node
                  (.leaf 0x26121e8401e09c301c0d060f01409020121c0d8684000cd030201d8e872640c)
                  (.leaf 0x0))
                (.node
                  (.leaf 0xac452211d88e8bf030c30b05428dacc02612610401eda13030c11d8e872f292)
                  (.leaf 0x0)))
              (.node
                (.node
                  (.leaf 0x968c2211c8442d80308b0b05428a28b092454511c84423f01c0d0622414a107)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x96e42211c84faa308c452238c84f9220ac452211dc4f861092451011c84ba7f)
                  (.leaf 0x0))))
            (.node
              (.node
                (.node
                  (.leaf 0x2612398401e61c301c0d061c81461020120803818e26041030200b05428030c)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x1c0d0608014698f030200b054284b0c01c0d0608014498f0121c0d8684048cd)
                  (.leaf 0x0)))
              (.node
                (.node
                  (.leaf 0x30a80b05428c29202612538401ec1de08c45220808431bf0ac552a14d4cc050)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x92451011c85227f08c45220808521bf092458111c85323f08c452240485317f)
                  (.leaf 0x0)))))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node
                  (.leaf 0x26120f0401e29c301c0d060741429020121c0d868320085030170b054280284)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x96b12211c84d2ff092455811c84d23f08c45222bc84d17f01208038184040cd)
                  (.leaf 0x0)))
              (.node
                (.node
                  (.leaf 0x8c45221f885f93f08c452208085fbbf0967d2211c85fabf092453e11c85f9ff)
                  (.leaf 0x0))
                (.node
                  (.leaf 0xac452211dacb8bf092451011c84ea7f08c452208084e9bf0ac452211c40e8ff)
                  (.leaf 0x0))))
            (.node
              (.node
                (.node
                  (.leaf 0x2612270401e39c301c0d0608014018f01208038189a38410121c0d868981085)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x92456591c84c21f0ac452211d94c0970ac452211c41f8ff026601017cbc6253)
                  (.leaf 0x0)))
              (.node
                (.node
                  (.leaf 0x1c984ba592a51480ac452211d28d857096932211c846a9c092454911c8469db)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x96f32211c8522bf092457911c8521ff08c45223c485213f096f02211c84fad8)
                  (.leaf 0x0)))))
          (.node
            (.node
              (.node
                (.node
                  (.leaf 0x30380b0542802cb026121b8401e21c301c0d060d814210201208038186a2041)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x265a60160aef1d108c45220808451bf0ac552a14d7ef0500121c0d8697cd88d)
                  (.leaf 0x0)))
              (.node
                (.node
                  (.leaf 0x12080381910a0450ac452211c41fb7f030870b05428d28c02612430401ed1d3)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x8c452208084b9bf0ac452211c40b8ff030200b05428f30c092ae102b558f27f)
                  (.leaf 0x0))))
            (.node
              (.node
                (.node
                  (.leaf 0x2612380401e220901c28139bc4a21470121c0d868dc20850966d361acd452bf)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x2612690401e59c301c0d063441459020120803819a05841096202211c84a33f)
                  (.leaf 0x0)))
              (.node
                (.node
                  (.leaf 0xac452211d4bf8bf030200b054280b0c026601017cbc0a5301c0d0608014098f)
                  (.leaf 0x0))
                (.node
                  (.leaf 0xac452211e0130bf096ff2211c852aff092457f11c852a3f0ac452211dfb28bf)
                  (.leaf 0x0))))))
        (.node
          (.node
            (.node
              (.node
                (.node
                  (.leaf 0x1208038185c184101c2d160805643880302a0b05428128402612148401e11c3)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x30ba0b054284acb01c2813ae44a49470121c0d869704885030205bad96a430c)
                  (.leaf 0x0)))
              (.node
                (.node
                  (.leaf 0x30830b054283acb02612410401e3a090121c0d8690238850121c0d8684010cd)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x96de2211c84caff08c452237484c97f0ac452211db8c8bf030200b05428c30c)
                  (.leaf 0x0))))
            (.node
              (.node
                (.node
                  (.leaf 0x1c28139744a19470121c0d868b818850305b1d8e87242920265a2c960ae41d1)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x8c452208084d1bf096cf2211c84cabf08c452233884c93f0ac452211d9ac87f)
                  (.leaf 0x0)))
              (.node
                (.node
                  (.leaf 0x1c0d0608014218f0121c0d8684020cd096a15027d3c52ff092454e91c84e9ff)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x1c0d0608014f98f0121c0d86840f8cd092457c91c8531ff08c45223e085313f)
                  (.leaf 0x0)))))
          (.node
            (.node
              (.node
                (.node
                  (.leaf 0x30410b054282acb02612200401e2a0901c28138fc4a29470303e0b054280a84)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x8c452232084b93f0ac452211d8eb87f092456311c84ea3f08c452231484e97f)
                  (.leaf 0x0)))
              (.node
                (.node
                  (.leaf 0x1c0d0623814490201208038191a484101c0d0608014198f0121c0d8684018cd)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x121c0d8684058cd0962076bb1d6cb3f08cea74881d0c9bf0ace77339440c8ff)
                  (.leaf 0x0))))
            (.node
              (.node
                (.node
                  (.leaf 0x1c0d0608014298f030760b054280acb026123a8401e0a0901c28139d04a0947)
                  (.leaf 0x0))
                (.node
                  (.leaf 0xac452211da6f0970ac452211c40d8ff030200b054286b0c026601017cbc6a53)
                  (.leaf 0x0)))
              (.node
                (.node
                  (.leaf 0x92ae102b558327f08c45222ac85f97f096aa2211c85faff092455491c85fa3f)
                  (.leaf 0x0))
                (.node
                  (.leaf 0x96202211c852b3f092451011c852a7f0ac452211c4128ff096202211c85233f)
                  (.leaf 0x0)))))))

theorem splitStep_5_iff (w : List AugSym) :
    splitStepCompactDFA_5.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      ValidPlus w ∧
        splitStepCompactDFA_4.acceptsNat ((audioactivePlus w).map fun c ↦ c.toFin.val) = true := by
  exact mealyCert_5.sound splitStepCompactDFA_5 splitStepCompactDFA_4 rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) w

end

end Papers.arxiv_2409_20341

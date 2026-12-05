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

public import Papers.arxiv_2409_20341.CosmoDFAs1

/-!
# Cosmological Step Certificates (Day 4)

Kernel-verified `CosmoStepCert` inclusion proofs for Day 4
of Section 3.3 of `arXiv:2409.20341`.

## Main results

- `cosmoStep_4_sound`: atomic factors of `audioactive u` for `u ∈ D_3` lie in `D_4`.
-/

namespace Papers.arxiv_2409_20341

public section

private abbrev nd := NatTree.node
private abbrev lf := NatTree.leaf
private def cosmoCert4P0 : Bucket4Set where
  depth := 8
  isEmpty := false
  entryBits := 20
  entryMask := 0xfffff
  c1 := 1068773441
  c2 := 217601753
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd
        (nd (lf 0x42820148ca050f0050d5) (lf 0x4102c090440902905cc5))
        (nd (lf 0x388d1104671044c0542d) (lf 0x41cb9418df3c4810589f)))
       (nd (nd (lf 0x1c81a) (lf 0x188e1)) (nd (lf 0xa0190585e) (lf 0x1c4dd14822)))
    let t1 : NatTree :=
      nd
       (nd
        (nd (lf 0x10439068200504001003) (lf 0x3c45339c11108e105c4b))
        (nd (lf 0x1c4891440f) (lf 0x48843414c11d41d)))
       (nd (nd (lf 0x414e7) (lf 0)) (nd (lf 0x4183f18898120190d85e) (lf 0x450153c49405c71)))
    let t2 : NatTree :=
      nd
       (nd
        (nd (lf 0x410f31d06a) (lf 0x384530d044))
        (nd (lf 0x3c8d111c0a1042a1040f) (lf 0x46042454bc42042050ff)))
       (nd (nd (lf 0x1d875) (lf 0x1d00e)) (nd (lf 0x985e) (lf 0x41015)))
    let t3 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c8be254300501e) (lf 0x41c33148e1054ab050ec))
        (nd (lf 0x1d4c9) (lf 0x454c11d03c10822)))
       (nd
        (nd (lf 0x4588b2583f1d421) (lf 0x3c87d3c8623849c1d50a))
        (nd (lf 0) (lf 0x1c4261c40b108ca)))
    let t4 : NatTree :=
      nd
       (nd (nd (lf 0x3847f250271c82f) (lf 0x50c4)) (nd (lf 0x41c8d3c8141c42414504) (lf 0)))
       (nd
        (nd (lf 0x4509325473148781449e) (lf 0x3843e))
        (nd (lf 0x450994507e388641cc14) (lf 0x108a205105)))
    let t5 : NatTree :=
      nd
       (nd
        (nd (lf 0x5c1f054bc050fd00402) (lf 0x3c8ea384ee1446509410))
        (nd (lf 0x1084e0543a) (lf 0x45c63384873846c05ca1)))
       (nd
        (nd (lf 0x384ad244261442400c0d) (lf 0x4546d414bb1088f))
        (nd (lf 0x24c1405c60) (lf 0x1d00c144a60d4a905070)))
    let t6 : NatTree :=
      nd
       (nd (nd (lf 0x4205b0a03d) (lf 0x104650944d)) (nd (lf 0x1d0a5) (lf 0)))
       (nd (nd (lf 0x410f8410861042409083) (lf 0x3c43e3841c)) (nd (lf 0x3c864) (lf 0x148a2094a9)))
    let t7 : NatTree :=
      nd
       (nd
        (nd (lf 0x10878094bc) (lf 0x4103238496))
        (nd (lf 0x4145841099) (lf 0x3c46c3c451388c21c43b)))
       (nd (nd (lf 0x3c4ad3881418424) (lf 0x1d410)) (nd (lf 0x148f6) (lf 0x3c8d305cf1)))
    let t8 : NatTree :=
      nd
       (nd (nd (lf 0x3c4a63842e) (lf 0x25448)) (nd (lf 0x410ff1085c) (lf 0x4542d3a019)))
       (nd
        (nd (lf 0x384d61c4e205032) (lf 0x3dc253dc0a1d0b7054a4))
        (nd (lf 0x4906a3c86b384541486b) (lf 0x4585e108360545805099)))
    let t9 : NatTree :=
      nd
       (nd
        (nd (lf 0x458a7414ab410ec10864) (lf 0x494573c4bf0901b0605b))
        (nd (lf 0x3c8e51043e) (lf 0x4903145816)))
       (nd
        (nd (lf 0x3c822) (lf 0x1047f05086))
        (nd (lf 0x244451d448104e6104cb) (lf 0x4105f384c30d0990d07e)))
    let t10 : NatTree :=
      nd
       (nd
        (nd (lf 0x41c4b3c42e) (lf 0x41040384bf1c86f14451))
        (nd (lf 0x388e51d4731485c) (lf 0x4906e3e0193c4b005c8d)))
       (nd (nd (lf 0x1c82e) (lf 0x144de09c07)) (nd (lf 0x41c713c454) (lf 0x1d01314836090990907e)))
    let t11 : NatTree :=
      nd
       (nd
        (nd (lf 0x38906) (lf 0x39c2539c0a3842a108da))
        (nd (lf 0x3c5043886b1d8d91443e) (lf 0x4601900001)))
       (nd
        (nd (lf 0x4189f2482e1d0e9054bb) (lf 0x4142d))
        (nd (lf 0x410f0410d5090d2) (lf 0x4504441cc53c4c3)))
    let t12 : NatTree :=
      nd
       (nd
        (nd (lf 0x388aa3888f188430502c) (lf 0x24847))
        (nd (lf 0x384841d8b106042058df) (lf 0x546d)))
       (nd (nd (lf 0) (lf 0x3884e)) (nd (lf 0x48469454a914862) (lf 0)))
    let t13 : NatTree :=
      nd
       (nd (nd (lf 0x4941010906) (lf 0x104791cc910509b05080)) (nd (lf 0x104fb054c1) (lf 0)))
       (nd
        (nd (lf 0x388a21045410453) (lf 0x54e7))
        (nd (lf 0x41cf13c8781c84709015) (lf 0x258552482f1ccd4)))
    let t14 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c88f3c4eb384ae1c843) (lf 0x414bc104b6))
        (nd (lf 0x41ca11d4b50a042) (lf 0x3c8f609093)))
       (nd (nd (lf 0x144cd) (lf 0x24c561d4db09006)) (nd (lf 0x410703887805015) (lf 0x41c60104f7)))
    let t15 : NatTree :=
      nd
       (nd
        (nd (lf 0x1d0e31d03105c33) (lf 0x1d0151cc561c8b214479))
        (nd (lf 0x41105144c7094c1) (lf 0x3c4d8)))
       (nd (nd (lf 0x3c4243c8a21445314438) (lf 0x988b)) (nd (lf 0) (lf 0x45c23454c6410c4)))
    let t16 : NatTree :=
      nd
       (nd (nd (lf 0x148e501816) (lf 0x41421)) (nd (lf 0x41488410e424417144bf) (lf 0)))
       (nd (nd (lf 0x41cfa25875) (lf 0x3c40f104c3094c6)) (nd (lf 0x384391c445) (lf 0x388e138507)))
    let t17 : NatTree :=
      nd
       (nd
        (nd (lf 0x981609472090b305076) (lf 0x384673844c05503))
        (nd (lf 0x3c8ca15c2515c0a10408) (lf 0x414dc104d6050f8)))
       (nd (nd (lf 0x1c417) (lf 0x388981042e)) (nd (lf 0x1d42d1d06e148ac) (lf 0x4100e0604b)))
    let t18 : NatTree :=
      nd
       (nd (nd (lf 0x1086b094af05816050ce) (lf 0)) (nd (lf 0x388ca4108c11c250942d) (lf 0x108ed)))
       (nd (nd (lf 0x388221c46f) (lf 0x144c3050a8)) (nd (lf 0x1d485050f4) (lf 0x450a31c895)))
    let t19 : NatTree :=
      nd
       (nd
        (nd (lf 0x49497144540d47209435) (lf 0x3dc113840f098a709503))
        (nd (lf 0x4504f19c25) (lf 0x410e03c8fe104b4050a0)))
       (nd
        (nd (lf 0x1d8161d457104bf050fc) (lf 0x450903c8981442e))
        (nd (lf 0x16019144b00507a0505f) (lf 0x108e5)))
    let t20 : NatTree :=
      nd
       (nd (nd (lf 0x4547c05ccf) (lf 0x41c41418824603d09c23)) (nd (lf 0x1d4bc) (lf 0x41477410b8)))
       (nd (lf 0) (nd (lf 0x4109b41092) (lf 0x3c4651d855)))
    let t21 : NatTree :=
      nd
       (nd (nd (lf 0x3c45d058b1) (lf 0x94610504a)) (nd (lf 0x45c50) (lf 0x3c8e1)))
       (nd (nd (lf 0x384c8) (lf 0x1d468108aa05855054cc)) (nd (lf 0x3c49e05c7b) (lf 0x1084310484)))
    let t22 : NatTree :=
      nd
       (nd (nd (lf 0x1c8281c469) (lf 0x410fd144d8050bd01409)) (nd (lf 0x148fe05109) (lf 0x10434)))
       (nd (nd (lf 0x1d0181cc74) (lf 0)) (nd (lf 0x2504609037) (lf 0)))
    let t23 : NatTree :=
      nd
       (nd (nd (lf 0x184bf098b1094f2094d7) (lf 0)) (nd (lf 0x1d046) (lf 0x38465)))
       (nd
        (nd (lf 0x2501824c741c85605cc0) (lf 0x144eb104ae09855050d0))
        (nd (lf 0x38424) (lf 0x4146d4108e14843)))
    let t24 : NatTree :=
      nd
       (nd
        (nd (lf 0x603d00805) (lf 0x410ce104871046c0508e))
        (nd (lf 0x48895148ea104ee) (lf 0x3c8ac384e6384cb1445d)))
       (nd (nd (lf 0x410a8) (lf 0x384081d108054f5)) (nd (lf 0x484243c4c7) (lf 0x104c8104ad)))
    let t25 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x3885c1846c)) (nd (lf 0x410a0) (lf 0)))
       (nd (nd (lf 0x388361d500) (lf 0x410fc090f9)) (nd (lf 0) (lf 0x450d24107a14814)))
    let t26 : NatTree :=
      nd
       (nd
        (nd (lf 0x9c6305c410588201c04) (lf 0x454721cc491c5011446c))
        (nd (lf 0x1d08a1049605477050b8) (lf 0x1c49a)))
       (nd
        (nd (lf 0x384b4) (lf 0x3c438148d30549d))
        (nd (lf 0x4204b1c459) (lf 0x388da144ad1081405092)))
    let t27 : NatTree :=
      nd
       (nd (nd (lf 0x41816414a4388ed14864) (lf 0x3c85c)) (nd (lf 0x1041c) (lf 0x9c50)))
       (nd (nd (lf 0x3c836) (lf 0)) (nd (lf 0x414f5) (lf 0x4846f3c4de)))
    let t28 : NatTree :=
      nd
       (nd
        (nd (lf 0x410bd05421) (lf 0x1d102))
        (nd (lf 0x3884315c1105cb9) (lf 0x41109148be05488050e4)))
       (nd
        (nd (lf 0x1d83f108c2) (lf 0x384fb05cfa))
        (nd (lf 0x1d05a1487d1049c0d4c1) (lf 0x45037384791d027)))
    let t29 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x48856458b1454f2)) (nd (lf 0x1d8521d0ef14898054dc) (lf 0x4185e)))
       (nd (nd (lf 0x45855410d0) (lf 0x41cc0)) (nd (lf 0x500e) (lf 0x1d46d148d10583f)))
    let t30 : NatTree :=
      nd
       (nd
        (nd (lf 0x454614104a) (lf 0x418b11d42b10507050f3))
        (nd (lf 0x947c3c843) (lf 0x946d0508c)))
       (nd (nd (lf 0x41855414cc) (lf 0)) (nd (lf 0x14481090a3) (lf 0x41c7b3c4791c412108d1)))
    let t31 : NatTree :=
      nd
       (nd (nd (lf 0x38434) (lf 0x4108014494)) (nd (lf 0x388be10898050e0) (lf 0x384b61c8660904f)))
       (nd
        (nd (lf 0x384f71c4e811c1109090) (lf 0x1d4971488f108be))
        (nd (lf 0x41ccf3c4cd) (lf 0x1d430050ba)))
    nd
     (nd
      (nd (nd (nd t0 t1) (nd t2 t3)) (nd (nd t4 t5) (nd t6 t7)))
      (nd (nd (nd t8 t9) (nd t10 t11)) (nd (nd t12 t13) (nd t14 t15))))
     (nd
      (nd (nd (nd t16 t17) (nd t18 t19)) (nd (nd t20 t21) (nd t22 t23)))
      (nd (nd (nd t24 t25) (nd t26 t27)) (nd (nd t28 t29) (nd t30 t31))))

private def cosmoCert4P1 : Bucket4Set where
  depth := 9
  isEmpty := false
  entryBits := 35
  entryMask := 0x7ffffffff
  c1 := 1765031559
  c2 := 1051534371
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd (nd (lf 0xbd189090) (lf 0)) (nd (lf 0x465e456008cbc4d8) (lf 0)))
       (nd (nd (lf 0x3ff2c2820) (lf 0)) (nd (lf 0) (lf 0x16072899a110e513340161c2658010c1105)))
    let t1 : NatTree :=
      nd
       (nd (nd (lf 0x1ff960838006b9d41d) (lf 0)) (nd (lf 0) (lf 0x8cbdc11)))
       (nd
        (nd (lf 0x851428400be285080) (lf 0x48142840040285080))
        (nd (lf 0x17c50a9ce304a14200ba94284000f49c895) (lf 0x860e388402854e7)))
    let t2 : NatTree :=
      nd
       (nd
        (nd (lf 0x3183130aa5c06261543010842e002c38814) (lf 0x26c3130aa4508422f80d0c4c2a8142108be))
        (nd (lf 0x188285070) (lf 0x335ce433008cbc494)))
       (nd
        (nd (lf 0x24b73a0b45c0628109ff8e2c45837694843) (lf 0x3850a0585b4e513ac2c942e38815285c71))
        (nd (lf 0x25c50b8e2469a5210c83142e388010c2820) (lf 0x31050b8e22a0a171c448142e38840285c71)))
    let t3 : NatTree :=
      nd
       (nd
        (nd (lf 0x3ff1c5c23) (lf 0x20210836))
        (nd (lf 0x2664211302f0e523944f90844c057210898) (lf 0x2621b0bc0448422600161c2568010c14bb)))
       (nd
        (nd (lf 0) (lf 0x3984284000908501e))
        (nd (lf 0xc5dce28085c085080) (lf 0x828a132286e714044f042840008cbc4eb)))
    let t4 : NatTree :=
      nd
       (nd
        (nd (lf 0x2e43128e45a86251c80c9ca42184e189472) (lf 0x3303128e45c862718c2c0c4a39008cbc454))
        (nd (lf 0x22a7290861a46251c89a9ca421802c38836) (lf 0x1aa4210c80f46251c8b1108465002c38898)))
       (nd
        (nd (lf 0x3eae73158931cae050a2395c0a) (lf 0x7fe38b8a0498e580645e1cae05021285458))
        (nd (lf 0x360c4e3184d395c0a) (lf 0x24472c032286e751a0af5ce62b025b9d468)))
    let t5 : NatTree :=
      nd
       (nd
        (nd (lf 0x14a3138c60448480640290900c939212019) (lf 0x31c4208a615c84806420142e5c824210864))
        (nd (lf 0x194420908280841398b7908229989394843) (lf 0x25442403258ce5210c2e90822980a212019)))
       (nd (nd (lf 0xffd6251c8b1108432008cbc8e1) (lf 0x18a210864)) (nd (lf 0) (lf 0x8cbc479)))
    let t6 : NatTree :=
      nd
       (nd
        (nd (lf 0x1944210d62f462530450dcec3a83d1894c1) (lf 0x26e3129824508421acc5dcec3a81421086b))
        (nd (lf 0xcc0c4a6096c2104c8) (lf 0x7fe5821c048c8421ac270c4a6083d1894f2)))
       (nd
        (nd (lf 0x25773a1c630ca150b45e8c4a30bff1c5090) (lf 0x7fe38a98c4d862806494dce8718a1b9d0e3))
        (nd (lf 0xa01428200fab9d0e3) (lf 0x17218a019)))
    let t7 : NatTree :=
      nd
       (nd
        (nd (lf 0x19a421028286e762c40890840a005210814) (lf 0x26050b07e45084103c2b90840a01421040f))
        (nd (lf 0x1ff8e2e318010c1032) (lf 0x1f573b16202884205003942c1f80414603d)))
       (nd (nd (lf 0) (lf 0x20a2869003bc906a)) (nd (lf 0x1ffd5280c0010c1c8d) (lf 0x3ff5894c1)))
    let t8 : NatTree :=
      nd
       (nd
        (nd (lf 0x48c8410f890dce85281d49d457) (lf 0xa850b13e03d27515c00860884803bc846f))
        (nd (lf 0x6b5cea6d8010c1092) (lf 0x8a10821f01421043e)))
       (nd
        (nd (lf 0x58740324a6e7137450dce26e808cbc4c7) (lf 0x2d842117c37ee713740465e232802c388da))
        (nd (lf 0x62ee7440892dce22c8010c1855) (lf 0x3ff2c10fc)))
    let t9 : NatTree :=
      nd
       (nd
        (nd (lf 0x2544238142a88470284d108e053ff2c1ccf) (lf 0))
        (nd (lf 0x19a423814062e7312408908e05005211c0a) (lf 0x4cc84702863908e05057211c0a)))
       (nd (nd (lf 0x2c3841c) (lf 0x9990827b8010c10b8)) (nd (lf 0) (lf 0x2c388e5)))
    let t10 : NatTree :=
      nd
       (nd
        (nd (lf 0xffc7143489a108411114210822) (lf 0x3d1890d2))
        (nd (lf 0x2d04209cc428a143905f1428720041458b1) (lf 0x35d2423804145c23)))
       (nd
        (nd (lf 0x2bd73b0aa3eae761546b5cec2a8010c10fc) (lf 0x4cb9d855))
        (nd (lf 0x1ff96085c0a1b9d855) (lf 0x18bb9d855)))
    let t11 : NatTree :=
      nd
       (nd
        (nd (lf 0xffcb0615497908411008cbc87d) (lf 0))
        (nd (lf 0x10c1ccf) (lf 0x1ff8e301e80414588b)))
       (nd
        (nd (lf 0x3bc8856) (lf 0x2c3849c))
        (nd (lf 0x5c9ca24f0a1b9d0e9) (lf 0xc510821c806ba5046)))
    let t12 : NatTree :=
      nd
       (nd
        (nd (lf 0x31a50b0aa32ca1637c5c5cea2b804146019) (lf 0x38942c6f822394438))
        (nd (lf 0x9250b0aa438a1637c55dcea2b89f210465) (lf 0x57210465)))
       (nd
        (nd (lf 0x24373b1b23eae71164b9942c2a866b9c459) (lf 0x18c6251841fd4ea240010c14c1))
        (nd (lf 0x1649390ac322e76364620c4a308a1b9c459) (lf 0xcd210465)))
    let t13 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x28050a1c001ca15084020a28518010c1cf1))
        (nd (lf 0xffcb0712c24942870004145c50) (lf 0x10c1cc0)))
       (nd
        (nd (lf 0x2d250a1d84c4e523d89714302590628604b) (lf 0x31050c0962a0a1812c4814302584028604b))
        (nd (lf 0x18c4211b42688423682c94302581528604b) (lf 0x2d650c09631c84121c00860a660010c10f8)))
    let t14 : NatTree :=
      nd
       (nd
        (nd (lf 0x62ee740386fdce807004145c63) (lf 0x24b7390cc286e7403850dce433025b9c866))
        (nd (lf 0x27050a1e63eae72199ff960e7880414585e) (lf 0x1fd4ec2a81ba9d855)))
       (nd
        (nd (lf 0x2ee4208482f46251b4269ca40a002c38843) (lf 0x7fe5821f04808423b43a8c4a36811210424))
        (nd (lf 0x18c4208482f0e5205023108212002c3843e) (lf 0x12c841150511ca40a0010c1882)))
    let t15 : NatTree :=
      nd
       (nd
        (nd (lf 0x4109410) (lf 0x7ff54a08cffd32210cb50c4a368010c1c4b))
        (nd (lf 0x5a084115012dce21d8041454c6) (lf 0x4145090)))
       (nd
        (nd (lf 0xb110822a002c39c0a) (lf 0x1b27289bc286e7324429084814825b9cc91))
        (nd (lf 0x2c672895a3eae732445d942e19866b9cc91) (lf 0xc6942e19821285c33)))
    let t16 : NatTree :=
      nd
       (nd
        (nd (lf 0x465e2668b249c46f) (lf 0x8c8c484c85e69446c))
        (nd (lf 0x7ff54b0ea2f46242641bb4a23601d49c843) (lf 0xc850a0be03d27210c07a4e237809085c1f)))
       (nd
        (nd (lf 0x2ba4208a835484115050dcea16865210454) (lf 0x2de4208a844c841150c5dcea168010c1015))
        (nd (lf 0x18c42096c2808411504d10825b04cb9d42d) (lf 0x2bd73a85a3eae750b40161c4830010c10a8)))
    let t17 : NatTree :=
      nd
       (nd
        (nd (lf 0x3006260580465e2120010c1c7b) (lf 0xba94284d96a189816))
        (nd (lf 0x198189099) (lf 0x23a31298c2f46260583a8c4c0b3ff2c142d)))
       (nd
        (nd (lf 0xae42085c100a1731401de444a802c38479) (lf 0x23c50b98a3748410b86690821701121042e))
        (nd (lf 0x18c42085c2688410b80161c46100a21042e) (lf 0xffc7152a465942a5d8010c10e4)))
    let t18 : NatTree :=
      nd
       (nd (lf 0) (nd (lf 0x3ffaa5027) (lf 0x1ffd52a183ff2c1c7b)))
       (nd
        (nd (lf 0x18bb9d015) (lf 0xffcb043900161c4478a1b9d015))
        (nd (lf 0x2c73084857ae740540161c277002c3842a) (lf 0x30e7290c849ca172e4309ca22e84cb9d015)))
    let t19 : NatTree :=
      nd
       (nd
        (nd (lf 0x31a50c0b6620a172e44f04284d8010c142d) (lf 0x11a695c25))
        (nd (lf 0xffcb040540a94285e837695c25) (lf 0)))
       (nd
        (nd (lf 0x5f142e5c854285477) (lf 0x22a72897e2eca1816c3b142e5c808cbc40f))
        (nd (lf 0x624e512fc85142e5c80f49c856) (lf 0xb994288291f3948ca)))
    let t20 : NatTree :=
      nd
       (nd
        (nd (lf 0x5b942a52027395c25) (lf 0x31272b84a154e570940c9cae12808cbc88f))
        (nd (lf 0x19c50a1a02d86271400465e22e822395c25) (lf 0x3183138a0380e57094620c4e28048189c50)))
       (nd
        (nd (lf 0x12050b9f4100a173e80161c2570010c14bc) (lf 0x8872904401ae9409c0161c2260010c1086))
        (nd (lf 0x25373a8da364e520880a9428400a1b9d46d) (lf 0x12bb9d46d)))
    let t21 : NatTree :=
      nd
       (nd
        (nd (lf 0x1ff960a36804145472) (lf 0xffcb042389b8c4c2f03fa9c417))
        (nd (lf 0x3ff1c507e) (lf 0x1ba9c417)))
       (nd
        (nd (lf 0x5a4a1710428942e20849285c41) (lf 0x5e8c4c2f004109006))
        (nd (lf 0x140285c41) (lf 0x8c8c4c2f0ce285c41)))
    let t22 : NatTree :=
      nd
       (nd
        (nd (lf 0x31e314084240a142f4318c50210402850bd) (lf 0xffc716178528c502106b28508c))
        (nd (lf 0x1ff960e6000414504f) (lf 0x9f53a08c1206281081fd4e82305018a042)))
       (nd
        (nd (lf 0xd2312088286e752f0b3108e08802c38408) (lf 0x490e511b090108e088492858b1))
        (nd (lf 0x2724238226606241102c0c48220010c10d5) (lf 0x16a729144138624110b90c4822002c38439)))
    let t23 : NatTree :=
      nd
       (nd
        (nd (lf 0xffd624111ff960862002c38864) (lf 0x7f53908e0232f1144035d2c3a802c3842e))
        (nd (lf 0xffcb0421800860a368010c1099) (lf 0x3ff2c14bc)))
       (nd (nd (lf 0x376944bf) (lf 0)) (nd (lf 0x10d2104fb) (lf 0x1310d07e)))
    let t24 : NatTree :=
      nd
       (nd
        (nd (lf 0xf64208a657484141c600c4a3685a394864) (lf 0x18831206e286e76148270c484c825b9d852))
        (nd (lf 0x4dc6242645e8c481b802c384bf) (lf 0x7a3128da0f4624264879ca4320010c183f)))
       (nd
        (nd (lf 0x12bb9c4e2) (lf 0x24c7291d44e484114c3984287a0041454a9))
        (nd (lf 0x7fe38a8e457484114c7d5ce271008cbc8d1) (lf 0x26410a1e84a88410b8911ca475003bc9410)))
    let t25 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x26642085c3244252bc2b90823f8010c1040))
        (nd (lf 0x620a142e001de442181d49d031) (lf 0x17c50a1f84304252bc29084a2680f49d031)))
       (nd
        (nd (lf 0x8cbc4a6) (lf 0x3ff589099))
        (nd (lf 0x17c50a1704a084114c879ca22a00414507e) (lf 0x61ce511505010822980f49c469)))
    let t26 : NatTree :=
      nd
       (nd
        (nd (lf 0x2b9082618010c1458) (lf 0x669082618112104c3))
        (nd (lf 0xffcb04100c5dcec1f8dfb9d83f) (lf 0x232f234c94dcec1f8a1b9d83f)))
       (nd (nd (lf 0xb594287f808cbc85c) (lf 0x2f8a143380465e45f006b9c40b)) (lf 0))
    let t27 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x10e285092)) (nd (lf 0xa108487c8cb285092) (lf 0x8608487c871285092)))
       (nd (lf 0) (nd (lf 0x1191894c1) (lf 0x6ba5855)))
    let t28 : NatTree :=
      nd
       (nd
        (nd (lf 0x23c50c0b62d86251f00484301e8010c14ab) (lf 0x4bc8412d04814302d84028605b))
        (nd (lf 0x31831202a5c06240541094302d802c3846c) (lf 0x3431202a062e750ac0161c4510010c14dc)))
       (nd
        (nd (lf 0x26050a9ea42ca142386194284717528502c) (lf 0x24e50a058438a153d457942c2f16928508e))
        (nd (lf 0xdc50a11c100a143c0201428161882850f0) (lf 0x25c50a058418a140b05f14281602a28502c)))
    let t29 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0xb3dce8188abb9d031)) (nd (lf 0x2e2e740c45a9ca23c864285488) (lf 0)))
       (nd
        (nd (lf 0x5b0c4c53808cbc453) (lf 0xb1210898))
        (nd (lf 0x620a173c487142c2f008cbe019) (lf 0x1fd4e41718628585e)))
    let t30 : NatTree :=
      nd
       (nd
        (nd (lf 0xb0394822) (lf 0xfab9d108))
        (nd (lf 0x43041280c5ce8098010c10c4) (lf 0x7d5cea368a1b9d108)))
       (nd
        (nd (lf 0x2ec72904413ea760fc1fd4ec1f81c08502c) (lf 0x31884210c4f042816008cbc86b))
        (nd (lf 0x821380e05c8470444d10842185428504a) (lf 0x8cbc8fe)))
    let t31 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x7ff54b0aa164a141c00a94283800728500e))
        (nd (lf 0x4b8a141c083142838002c39c25) (lf 0x2de420a0e2a0a141c048142838040285070)))
       (nd
        (nd (lf 0x18c42382205084125808908232914210496) (lf 0x7fe58295616c841194b80c4a1698c18942d))
        (nd (lf 0x3ff2c14dc) (lf 0x18a729044124a140544d108e08802c3847f)))
    let t32 : NatTree :=
      nd
       (nd
        (nd (lf 0x8050c08404484234424942a368a1b9d102) (lf 0xa250a8da428a181085f143021002c38484))
        (nd (lf 0x7ff54884c2dca181081210821c805210408) (lf 0x312728848304a181080c9ca212002c38453)))
       (nd
        (nd (lf 0x16773a0dc428a153705f142a6e0762854dc) (lf 0x15773a0dc304a152ac20142a6e0152854ab))
        (nd (lf 0x85142a558be2854ab) (lf 0x27050a95649ca1537048142a558402854ab)))
    let t33 : NatTree :=
      nd
       (nd (nd (lf 0x167b9d457) (lf 0x6ba482f)) (nd (lf 0) (lf 0x16e2850fd)))
       (nd
        (nd (lf 0x7fe582140574842191ffd5262b065210864) (lf 0x2de4210c82aee750408990843204b210864))
        (nd (lf 0x2d250a0805a084219050108432049285040) (lf 0x19c50a8da144a1410001de48370010c1c60)))
    let t34 : NatTree :=
      nd
       (nd
        (nd (lf 0x10c107a) (lf 0))
        (nd (lf 0x31773a8424a6e743bc5c9ca43c002c3840f) (lf 0x339cae0510c1090b3)))
       (nd
        (nd (lf 0x4f042a558402850c4) (lf 0x7fe5838c0478a143102e042a558010c189f))
        (nd (lf 0x1ffd52a39808cbc8e5) (lf 0x730854ab)))
    let t35 : NatTree :=
      nd
       (nd
        (nd (lf 0x428a1539c645ce244806ba4417) (lf 0x465e43c004145855))
        (nd (lf 0) (lf 0x4a6e7122490dce24491e2854e7)))
       (nd
        (nd (lf 0x1ffd5263a002c3886b) (lf 0))
        (nd (lf 0x2ec72881e4d08412b81fd4e8138010c10a0) (lf 0x2c442095c4a6e763645a108226002c384c8)))
    let t36 : NatTree :=
      nd
       (nd
        (nd (lf 0x2d250b02c37ee7508428942c0b049285816) (lf 0x4e0a1730094dcea108a1b9d421))
        (nd (lf 0x7fe38a8c2500a1605832142c0b011210479) (lf 0x19c50b02c13ea711141fd4e222806ba5473)))
       (nd
        (nd (lf 0xb19ca468818b9c828) (lf 0x8cbc843))
        (nd (lf 0x4842a1d0010c1c33) (lf 0x85142e60008cbc43e)))
    let t37 : NatTree :=
      nd
       (nd
        (nd (lf 0x879ca21f02339443e) (lf 0xffcb0812c1bb4a212006ba4c74))
        (nd (lf 0) (lf 0x1ff8e300c91a694424)))
       (nd
        (nd (lf 0x7ff54905e36062424c60942e60002c388be) (lf 0x2c672911e09ce5223c0465ee05002c3885c))
        (nd (lf 0x2e872911e4cc8424185e1ca4478010c10f3) (lf 0x5d4a173001fd4e80c01ba9d018)))
    let t38 : NatTree :=
      nd
       (nd
        (nd (lf 0xba9434100712854bb) (lf 0xc6943410006ba4c56))
        (nd (lf 0x286e7138860943410055394451) (lf 0x129b9c4e2)))
       (nd
        (nd (lf 0x8a9cae128bb286820) (lf 0x16d395c25))
        (nd (lf 0x4c4e570941fd4ea1801ba9d430) (lf 0x1684210f02b8a142380161c4688010c18df)))
    let t39 : NatTree :=
      nd
       (nd
        (nd (lf 0x1ffac6a390010c2042) (lf 0x14472b84a4e0a1a080035d22130041454f2))
        (nd (lf 0) (lf 0x4d8624054020a2a608010c204b)))
       (nd
        (nd (lf 0xffcb041e8c29428470b618904f) (lf 0x7ff54882e4a08413b8501082770010c10e0))
        (nd (lf 0x2c44209ac438a152ec318c481b8010c1421) (lf 0x13e421184058e6226029908215016398843)))
    let t40 : NatTree :=
      nd
       (nd (nd (lf 0x1ff961021133210814) (lf 0x121b9d4c9)) (nd (lf 0x3bc9457) (lf 0x3ff5894a9)))
       (nd
        (nd (lf 0x19a42111e04484223c07a4ea08002c38878) (lf 0x13e42111e16c84223c2b90844783d18907e))
        (nd (lf 0x1743120fc2c92750403810844784e18907e) (lf 0x6606241f892dcea428dd210814)))
    let t41 : NatTree :=
      nd
       (nd
        (nd (lf 0x6606252a4b110841110f39485c) (lf 0x18c4210281386252a5ffac483f014210822))
        (nd (lf 0x254421028496e732444d10840a002c384fb) (lf 0x2364210440f46252a40b908411006ba5448)))
       (nd
        (nd (lf 0x2e650a85a1aca150b431108e12846211c25) (lf 0x23042384a1b4a150b430108e1284928542d))
        (nd (lf 0x7fe5839725848470946a908e12811211c25) (lf 0x2ee42384a058e62384a0142a168d7211c25)))
    let t42 : NatTree :=
      nd
       (nd (lf 0) (nd (lf 0) (lf 0x6c0c4a5e008cbc49e)))
       (nd
        (nd (lf 0x7fe990848ffc715304921ca44c0b7285c7b) (lf 0x5d4a181088f9ca2530cc3948d3))
        (nd (lf 0x61394836) (lf 0xffc7153c8c49ca44c115394898)))
    let t43 : NatTree :=
      nd
       (nd
        (nd (lf 0x49285ca1) (lf 0x391ca42e002c38424))
        (nd (lf 0x1b272917c2c48411b008908236002c388ed) (lf 0x2664208d827c8411b02b9082360112108a2)))
       (nd
        (nd (lf 0x27050c0841b4a140549f9ca469808cbc898) (lf 0x18650a02a240a181080465e41b0010c1cb9))
        (nd (lf 0x500a1405495dcec0b064286042) (lf 0xbb2850a8)))
    let t44 : NatTree :=
      nd
       (nd
        (nd (lf 0x3ffaa4847) (lf 0x465e47b003bc9497))
        (nd (lf 0x4c0a14354661ca258018b9c412) (lf 0x1ff960e3890e2850d5)))
       (nd
        (nd (lf 0x2c0e5114c269cb00c844394453) (lf 0x7fed311302946271406b5ce85b867396019))
        (nd (lf 0x17e7288a62f0e5806412dce81e01310d4c1) (lf 0x1a27288a62cee75040b3dcea080a2396019)))
    let t45 : NatTree :=
      nd
       (nd
        (nd (lf 0x9f53905c17021a0800465e21c0010c14e7) (lf 0x8a9ca23618bb9c4dd))
        (nd (lf 0xc49ca2360112104bf) (lf 0x4fce512c009886a548010c1080)))
       (nd
        (nd (lf 0x188841090a0142a3684cb9c49a) (lf 0x30c50a13235ae712688714284c89a210424))
        (nd (lf 0xffea95120c5dce24d0af285099) (lf 0x14373893415821a080b4942a36804145461)))
    let t46 : NatTree :=
      nd
       (nd
        (nd (lf 0x2537391640232f13786390900c817212019) (lf 0x3ff2c1080))
        (nd (lf 0x9990900c808cbc4ad) (lf 0x3ff2c14e7)))
       (nd
        (nd (lf 0x1ba424032364e514106690900c866b9d05a) (lf 0x1917391642c0e5103c221ca207806ba4c14))
        (nd (lf 0x243739164364e5103c629ca2078a1b9c8b2) (lf 0x95dce459003bc8424)))
    let t47 : NatTree :=
      nd
       (nd
        (nd (lf 0x2c384f7) (lf 0x1544240325b4e523f84d10900c81310d472))
        (nd (lf 0x5c4e521ac6c9ca435866b9d485) (lf 0x2cc42403243ce521ac6310900c82339486b)))
       (nd
        (nd (lf 0xfab9c8b2) (lf 0x24042403230ca1421824942a5e037694898))
        (nd (lf 0xffd32515c0465e40a008cbc504) (lf 0x500a152f08e142a5e05e694898)))
    let t48 : NatTree :=
      nd
       (nd
        (nd (lf 0xc442108611884210c10943410015286820) (lf 0x16e50d04013ea730501fd4e60a0010c1ca1))
        (nd (lf 0x12050d040190a1a08020143410011210843) (lf 0x2ee421086478a1a080851434100be286820)))
       (nd
        (nd (lf 0x7fe38a088322e742285b94283d006ba5018) (lf 0xc4142a6e004145816))
        (nd (lf 0x3ff1c5037) (lf 0x1ff8e2a36bff1c5099)))
    let t49 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe5821d814c8421380b1cc25f8010c10ff) (lf 0x2e87288ca498e5131c911ca2638bc394465))
        (nd (lf 0x645cea5a8010c10ce) (lf 0x2c67288ca09ce5119408908470802c388ca)))
       (nd
        (nd (lf 0xb5942a6e129b9d00e) (lf 0xffcb042f4af5ce24d07308549d))
        (nd (lf 0xa1b9c4e8) (lf 0x3eae712682b042a4e806ba4445)))
    let t50 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe58219c2f462622c8e8c4c458d6b9c86f) (lf 0x15773a92e27821a080b3dcea4b95eb9c86f))
        (nd (lf 0x7a31208831062622c5b942c58873086820) (lf 0x7fe5821fe190a171802a9ca43e809086820)))
       (nd
        (nd (lf 0xffda611b09b0c4a168c8b9ccd4) (lf 0x1e8c4c0b0fab9ccd4))
        (nd (lf 0x12bb9ccd4) (lf 0x2537399a8486e733500d0c4a16808cbc8ea)))
    let t51 : NatTree :=
      nd
       (nd
        (nd (lf 0x70210467) (lf 0x6ba5430))
        (nd (lf 0xae42115407c4250d40161ce088010c10ec) (lf 0)))
       (nd
        (nd (lf 0x23850b16214062708c240c4e11970189c23) (lf 0x5a86241106c0c4c58808cbc4bf))
        (nd (lf 0xc78c4e11863189c23) (lf 0x500a162c4528c4e11808cbc862)))
    let t52 : NatTree :=
      nd
       (nd
        (nd (lf 0x7feb1a088334842394089084728010c1070) (lf 0x15c8423941010820e0010c100e))
        (nd (lf 0x7fe5821e0ffcb040b1ff8e28518fab9d4bc) (lf 0x7a31214603d27525c020a2849802c38467)))
       (nd (nd (lf 0) (lf 0x132085503)) (nd (lf 0x1ff96102d873085503) (lf 0)))
    let t53 : NatTree :=
      nd
       (nd
        (nd (lf 0x6488484181639846c) (lf 0x28050b9425cca1723435942e46bffaa4445))
        (nd (lf 0x10c109083) (lf 0x8e142e50808cbdc25)))
       (nd
        (nd (lf 0x7fe582910294628064348c500c808cbc4b0) (lf 0x9d8c500c808cbc822))
        (nd (lf 0x4a6e75400360c500c84818a019) (lf 0x1b43140322e86280642b04283b021285032)))
    let t54 : NatTree :=
      nd
       (nd
        (nd (lf 0xea3121200f46242400161c22a0010c108e) (lf 0x7a31298c00b0e12d8008608780010c102c))
        (nd (lf 0x18031212027c8412702b90824e0010c14f5) (lf 0xb50c48480fab9d015)))
       (nd
        (nd (lf 0x58709cc1cc2142e80b1cce1280f49c424) (lf 0x5871044634a144240ea4e2120010c205b))
        (nd (lf 0xffd6261788e8c4851806b9c81a) (lf 0x8cbc4c3)))
    let t55 : NatTree :=
      nd
       (nd
        (nd (lf 0x1310d099) (lf 0x16a1894f2))
        (nd (lf 0x2b908461004146042) (lf 0xffcb0728486084a6b8bc3944c3)))
       (nd
        (nd (lf 0x1743130bc1a462718c270c4c2f008cbc8a2) (lf 0x2763138c60232f11b0cc0c4c2f002c388e1))
        (nd (lf 0x903138c60f46261780161c4270010c1488) (lf 0x1b43138c62e862718c9b0c4e31804145044)))
    let t56 : NatTree :=
      nd
       (nd
        (nd (lf 0x1f57390deffcb073e85e1ca2170402850fc) (lf 0x218212a061808410d0511ca21704cb9c86f))
        (nd (lf 0x2e2728a0849ca143f050dce437806ba482e) (lf 0xc5dce43784d39442e)))
       (nd
        (nd (lf 0xffcb060586e908e05022394862) (lf 0xffcb05290a1084a8191b21040f))
        (nd (lf 0x1fd4e41781ba9c82f) (lf 0x624e523848a9ca47081721040f)))
    let t57 : NatTree :=
      nd
       (nd
        (nd (lf 0x232f10b8020a281b8010c18b1) (lf 0x119790c80105151b405108e05003bc9031))
        (nd (lf 0x3ff2c1c41) (lf 0xb3108e050c6211c0a)))
       (nd
        (nd (lf 0x48084132c7d5cec0b0010c10bd) (lf 0x21450b99e2f8a1733c035ce806003bc8469))
        (nd (lf 0x4a6e7605850dcec0b0010c108c) (lf 0x2cf73a0dc062e761482d1ca22a002c384b4)))
    let t58 : NatTree :=
      nd
       (nd
        (nd (lf 0x21450a1701aca1812c528c501e8762850b8) (lf 0x2e650c0964d4e510908a9ca2120402850b8))
        (nd (lf 0x31831407a3106280f4240c501e8010c1cfa) (lf 0xffcb062c49394285c0b618a03d)))
       (nd
        (nd (lf 0xb19ca212002c38465) (lf 0x1ff8e302116a1890d2))
        (nd (lf 0x161c21a0010c1816) (lf 0x2242095a00b0e125800860a520010c10d0)))
    let t59 : NatTree :=
      nd
       (nd (nd (lf 0x6318988b) (lf 0x10c1c41)) (nd (lf 0x35d2c1f8041454bc) (lf 0)))
       (nd
        (nd (lf 0x28050b0aa37884121c1fd4ec3a84cb9cc56) (lf 0x2d042090e4a084121c6b5ce62b0a0210487))
        (nd (lf 0x3177398ac30ca161545d942c2a86b285855) (lf 0x1437398ac1b4a161541e8c4c4580f49d06a)))
    let t60 : NatTree :=
      nd
       (nd
        (nd (lf 0x50dce66a10e28583f) (lf 0x7ff549828496e762c410942c4101310d044))
        (nd (lf 0x7c42406c0465e4650041458a7) (lf 0x197211c25)))
       (nd
        (nd (lf 0x18bb9d50a) (lf 0x5d0c4a548a1b9d50a))
        (nd (lf 0x1fd4e63a002c38487) (lf 0x1ffd524170010c105f)))
    let t61 : NatTree :=
      nd
       (nd
        (nd (lf 0x638847094020a2a3e0010c185e) (lf 0x2cc42384a31884709427d4ea3983fa9d473))
        (nd (lf 0x4d108e128010c1cc5) (lf 0x4145015)))
       (nd
        (nd (lf 0x1c8e5125036942e25849285c4b) (lf 0x30ca1712c335cec588376948e1))
        (nd (lf 0x28050b896150a1712c0161c2618010c10fd) (lf 0x879ca24a0010c109b)))
    let t62 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe58398a470a142805d942a66008cbc481) (lf 0x18d2854cc))
        (nd (lf 0x4b8a143e08314287c00414542d) (lf 0x3ff4c9031)))
       (nd
        (nd (lf 0x17c50b98003d2741b80161c455002c384d6) (lf 0x2d650b9e2ffcb0426c48142e60040285cc0))
        (nd (lf 0x16493a0dc19ce522b020142e7883fa9c426) (lf 0x7fe38b02c4c4e513600f884c2f002c38507)))
    let t63 : NatTree :=
      nd
       (nd (nd (lf 0x1752854ab) (lf 0x3ff2c105f)) (nd (lf 0xfea731580dd4e62b0010c1477) (lf 0)))
       (nd
        (nd (lf 0x488e57044511cae08867394481) (lf 0x59ee741a857942a608abb9d06a))
        (nd (lf 0) (lf 0xffea960fcc3142a6090e2854c1)))
    nd
     (nd
      (nd
       (nd (nd (nd t0 t1) (nd t2 t3)) (nd (nd t4 t5) (nd t6 t7)))
       (nd (nd (nd t8 t9) (nd t10 t11)) (nd (nd t12 t13) (nd t14 t15))))
      (nd
       (nd (nd (nd t16 t17) (nd t18 t19)) (nd (nd t20 t21) (nd t22 t23)))
       (nd (nd (nd t24 t25) (nd t26 t27)) (nd (nd t28 t29) (nd t30 t31)))))
     (nd
      (nd
       (nd (nd (nd t32 t33) (nd t34 t35)) (nd (nd t36 t37) (nd t38 t39)))
       (nd (nd (nd t40 t41) (nd t42 t43)) (nd (nd t44 t45) (nd t46 t47))))
      (nd
       (nd (nd (nd t48 t49) (nd t50 t51)) (nd (nd t52 t53) (nd t54 t55)))
       (nd (nd (nd t56 t57) (nd t58 t59)) (nd (nd t60 t61) (nd t62 t63)))))

private def cosmoCert4Bad2 : Bucket4Set where
  depth := 3
  isEmpty := false
  entryBits := 20
  entryMask := 0xfffff
  c1 := 536102355
  c2 := 1340244349
  s1 := 17
  s2 := 19
  tree :=
    nd
     (nd
      (nd (lf 0x45044384e63846738454) (lf 0x3c42438465))
      (nd (lf 0x41cb93c8433888f) (lf 0x38864385073845338439)))
     (nd (nd (lf 0x4547239c25384ee) (lf 0x410b8384fb38487)) (nd (lf 0x4108e) (lf 0x414dc)))

private def cosmoCert_4 : CosmoStepCert where
  p0 := cosmoCert4P0
  p1 := cosmoCert4P1
  bad2 := cosmoCert4Bad2

private theorem cosmoCert_4_init :
    cosmoCert_4.p0.contains (packCosmo0 0 0 0) = true := rfl

private theorem cosmoCert_4_p0_c0 :
    checkRange (cosmoCert_4.p0.checkBucket (checkP0Entry cosmoDFA_3 cosmoDFA_4 cosmoCert_4))
      256 6 0 = true := rfl
private theorem cosmoCert_4_p0_c1 :
    checkRange (cosmoCert_4.p0.checkBucket (checkP0Entry cosmoDFA_3 cosmoDFA_4 cosmoCert_4))
      256 6 64 = true := rfl
private theorem cosmoCert_4_p0_c2 :
    checkRange (cosmoCert_4.p0.checkBucket (checkP0Entry cosmoDFA_3 cosmoDFA_4 cosmoCert_4))
      256 6 128 = true := rfl
private theorem cosmoCert_4_p0_c3 :
    checkRange (cosmoCert_4.p0.checkBucket (checkP0Entry cosmoDFA_3 cosmoDFA_4 cosmoCert_4))
      256 6 192 = true := rfl
private theorem cosmoCert_4_p0 :
    cosmoCert_4.p0.checkAll (checkP0Entry cosmoDFA_3 cosmoDFA_4 cosmoCert_4) = true := by
  apply Bucket4Set.checkAll_of_checkRange
  have h_0_0 := checkRange_of_halves cosmoCert_4_p0_c0 cosmoCert_4_p0_c1
  have h_0_1 := checkRange_of_halves cosmoCert_4_p0_c2 cosmoCert_4_p0_c3
  exact checkRange_of_halves h_0_0 h_0_1

private theorem cosmoCert_4_p1_c0 :
    checkRange (cosmoCert_4.p1.checkBucket (checkP1Entry cosmoDFA_3 cosmoDFA_4 cosmoCert_4))
      512 6 0 = true := rfl
private theorem cosmoCert_4_p1_c1 :
    checkRange (cosmoCert_4.p1.checkBucket (checkP1Entry cosmoDFA_3 cosmoDFA_4 cosmoCert_4))
      512 6 64 = true := rfl
private theorem cosmoCert_4_p1_c2 :
    checkRange (cosmoCert_4.p1.checkBucket (checkP1Entry cosmoDFA_3 cosmoDFA_4 cosmoCert_4))
      512 6 128 = true := rfl
private theorem cosmoCert_4_p1_c3 :
    checkRange (cosmoCert_4.p1.checkBucket (checkP1Entry cosmoDFA_3 cosmoDFA_4 cosmoCert_4))
      512 6 192 = true := rfl
private theorem cosmoCert_4_p1_c4 :
    checkRange (cosmoCert_4.p1.checkBucket (checkP1Entry cosmoDFA_3 cosmoDFA_4 cosmoCert_4))
      512 6 256 = true := rfl
private theorem cosmoCert_4_p1_c5 :
    checkRange (cosmoCert_4.p1.checkBucket (checkP1Entry cosmoDFA_3 cosmoDFA_4 cosmoCert_4))
      512 6 320 = true := rfl
private theorem cosmoCert_4_p1_c6 :
    checkRange (cosmoCert_4.p1.checkBucket (checkP1Entry cosmoDFA_3 cosmoDFA_4 cosmoCert_4))
      512 6 384 = true := rfl
private theorem cosmoCert_4_p1_c7 :
    checkRange (cosmoCert_4.p1.checkBucket (checkP1Entry cosmoDFA_3 cosmoDFA_4 cosmoCert_4))
      512 6 448 = true := rfl
private theorem cosmoCert_4_p1 :
    cosmoCert_4.p1.checkAll (checkP1Entry cosmoDFA_3 cosmoDFA_4 cosmoCert_4) = true := by
  apply Bucket4Set.checkAll_of_checkRange
  have h_0_0 := checkRange_of_halves cosmoCert_4_p1_c0 cosmoCert_4_p1_c1
  have h_0_1 := checkRange_of_halves cosmoCert_4_p1_c2 cosmoCert_4_p1_c3
  have h_0_2 := checkRange_of_halves cosmoCert_4_p1_c4 cosmoCert_4_p1_c5
  have h_0_3 := checkRange_of_halves cosmoCert_4_p1_c6 cosmoCert_4_p1_c7
  have h_1_0 := checkRange_of_halves h_0_0 h_0_1
  have h_1_1 := checkRange_of_halves h_0_2 h_0_3
  exact checkRange_of_halves h_1_0 h_1_1

private theorem cosmoCert_4_p2 :
    cosmoCert_4.bad2.checkAll (checkP2Entry cosmoDFA_3 cosmoCert_4) = true := rfl

private theorem cosmoCert_4_check :
    cosmoCert_4.check cosmoDFA_3 cosmoDFA_4 = true :=
  CosmoStepCert.check_of_parts cosmoCert_4_init cosmoCert_4_p0
    cosmoCert_4_p1 cosmoCert_4_p2

/-- Day-4 inclusion step: every atomic factor of `audioactive u` for
`u ∈ cosmoDFA_3` (`u ∈ DayOne`) is accepted by `cosmoDFA_4`. -/
theorem cosmoStep_4_sound (u v : List Sym)
    (hu : cosmoDFA_3.acceptsNat (u.map fun a ↦ a.toFin.val) = true)
    (hu_day : u ∈ DayOne) (hv : IsAtomicFactor v (audioactive u)) :
    cosmoDFA_4.acceptsNat (v.map fun a ↦ a.toFin.val) = true :=
  CosmoStepCert.sound cosmoDFA_3 cosmoDFA_4 cosmoCert_4 cosmoCert_4_check
    rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    u v hu hu_day hv

end

end Papers.arxiv_2409_20341

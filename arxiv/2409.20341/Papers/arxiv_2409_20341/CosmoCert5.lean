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
# Cosmological Step Certificates (Day 5)

Kernel-verified `CosmoStepCert` inclusion proofs for Day 5
of Section 3.3 of `arXiv:2409.20341`.

## Main results

- `cosmoStep_5_sound`: atomic factors of `audioactive u` for `u ∈ D_4` lie in `D_5`.
-/

namespace Papers.arxiv_2409_20341

public section

private abbrev nd := NatTree.node
private abbrev lf := NatTree.leaf
private def cosmoCert5P0 : Bucket4Set where
  depth := 8
  isEmpty := false
  entryBits := 20
  entryMask := 0xfffff
  c1 := 1373145423
  c2 := 607318031
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd
        (nd (lf 0x54933c97341d2c104cc) (lf 0x5183454ba3c4a9050b5))
        (nd (lf 0x4940f41cb40513a) (lf 0)))
       (nd
        (nd (lf 0x3841d1c8363849205c3b) (lf 0x1d101455721049d10884))
        (nd (lf 0x41d681058e108fc) (lf 0x1d980)))
    let t1 : NatTree :=
      nd
       (nd
        (nd (lf 0x145761091a) (lf 0x3c4f639c1010443058ea))
        (nd (lf 0x4210241159144f1) (lf 0x1d48b1d02f4544e05097)))
       (nd
        (nd (lf 0x41c4d410a5450f54912b) (lf 0x388be38574))
        (nd (lf 0x4103a149991056f) (lf 0x144c2108591047209575)))
    let t2 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c52f388f43886d10416) (lf 0x940f))
        (nd (lf 0x3840e109650987b) (lf 0x384fe4841d1048e05167)))
       (nd
        (nd (lf 0x9913385541d12e41d2a) (lf 0x494e5410ab3883e))
        (nd (lf 0x384cf410fd1045205ce0) (lf 0x1048a1c4110944b09071)))
    let t3 : NatTree :=
      nd
       (nd
        (nd (lf 0x1d0d41d0c71488d0994d) (lf 0x414d21497d4948b3c8a6))
        (nd (lf 0x3c4b81d05c) (lf 0x3c9651d5401d14c1893b)))
       (nd
        (nd (lf 0x1d44b0d089) (lf 0x410df3c8db104270609c))
        (nd (lf 0x3c88d3c9533c56c05579) (lf 0x3842c1d0131cc39090cb)))
    let t4 : NatTree :=
      nd
       (nd
        (nd (lf 0x418ea388e21445241129) (lf 0x3c4412543810561))
        (nd (lf 0x504c09115054c6050df) (lf 0x3c9901cd66104f6)))
       (nd
        (nd (lf 0x1d9574905c1494f45033) (lf 0x38899))
        (nd (lf 0x460693c57a1d1111c943) (lf 0x1d9081c8531099110984)))
    let t5 : NatTree :=
      nd
       (nd
        (nd (lf 0x411831d516) (lf 0x1094741c3b3c91e3c48e))
        (nd (lf 0x3c486388b7384d045878) (lf 0x1458610937)))
       (nd
        (nd (lf 0x3c4521057f090ae) (lf 0x3c55c1c54b1048205d2a))
        (nd (lf 0x3896b1d178) (lf 0x38477050fd05c981c4d3)))
    let t6 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c46e4104c1c45d410e3) (lf 0x3c9454594d148bb05d2c))
        (nd (lf 0x454da414c61d56e1090a) (lf 0x454c6384b005cb4)))
       (nd
        (nd (lf 0x4209c108493c8fc09572) (lf 0x410331c42e09468))
        (nd (lf 0x3c8843c49d) (lf 0x1451d108c105d6800001)))
    let t7 : NatTree :=
      nd
       (nd
        (nd (lf 0x1d079104080945b09124) (lf 0x45523410814115e10505))
        (nd (lf 0x3c443) (lf 0x3c91a3c8ed0610241ce0)))
       (nd
        (nd (lf 0x4116738539104bc05195) (lf 0x3843c1d41705c4d050a5))
        (nd (lf 0x39c1e1c5001447a0916d) (lf 0x10541)))
    let t8 : NatTree :=
      nd
       (nd
        (nd (lf 0x4115d188f8055200518b) (lf 0x45c1c3c84f2586005081))
        (nd (lf 0x25037388843849d39cb3) (lf 0x389811051d0500900805)))
       (nd (nd (lf 0) (lf 0x41cc9411143c8f805536)) (nd (lf 0x38945) (lf 0x5cb93846e14427054b1)))
    let t9 : NatTree :=
      nd
       (nd
        (nd (lf 0x41d5f385891d54a108d9) (lf 0x3c4c2))
        (nd (lf 0x1047a) (lf 0x1c8201c4461096b0a035)))
       (nd
        (nd (lf 0x4107e06809494d141c26) (lf 0x1d51b3c5861d134148ed))
        (nd (lf 0x60301c40a149650d87b) (lf 0x3c50b1d4961448e)))
    let t10 : NatTree :=
      nd
       (nd
        (nd (lf 0x388a438452) (lf 0x415643c592148fc))
        (nd (lf 0x3c4e93c41d) (lf 0x188ad148361449d1045a)))
       (nd
        (nd (lf 0x3c556388fa384e4) (lf 0x148fa3841605c34))
        (nd (lf 0x3c8c53848e05cac05104) (lf 0x1493809424)))
    let t11 : NatTree :=
      nd
       (nd
        (nd (lf 0x1d0a0148591043c0d575) (lf 0x41d8c10539050251087f))
        (nd (lf 0x3c4773881b1d40f48533) (lf 0x9013385311d4ff144c4)))
       (nd
        (nd (lf 0x1d4234118b185761491a) (lf 0x4607d148840911c054c0))
        (nd (lf 0x3c5411d8aa05cf90515e) (lf 0x38541149851094f05061)))
    let t12 : NatTree :=
      nd
       (nd
        (nd (lf 0x108a4414dc09159) (lf 0x4895841d224944b05033))
        (nd (lf 0x1c474410d8090ee4589e) (lf 0x3853f1c958104c205575)))
       (nd
        (nd (lf 0x14541104fe104f105d8c) (lf 0x4280942048104d03dc1e))
        (nd (lf 0x384f61d4d11cd03144af) (lf 0x94a3414b6)))
    let t13 : NatTree :=
      nd
       (nd
        (nd (lf 0x41536148c105564) (lf 0x3c45a384311d00b10587))
        (nd (lf 0x414b114849) (lf 0x1d0123c44a1050f)))
       (nd
        (nd (lf 0x45085410093c42b) (lf 0x455274113a3c5281c517))
        (nd (lf 0x45468108290d15938937) (lf 0x148511d0471c49f18836)))
    let t14 : NatTree :=
      nd
       (nd
        (nd (lf 0x410251055a09089) (lf 0x1c90d1c5330515d10477))
        (nd (lf 0x184c21894f) (lf 0x1d0631c8880910e050d8)))
       (nd
        (nd (lf 0x414c01d86005cc905114) (lf 0x3c8fa))
        (nd (lf 0x1097d) (lf 0x3890a144e911c101088d)))
    let t15 : NatTree :=
      nd
       (nd
        (nd (lf 0x41c344108c3c494) (lf 0x4211814507104c405d5f))
        (nd (lf 0x4542414973105490906b) (lf 0x41cac411043c50c14876)))
       (nd
        (nd (lf 0x4105e3c93c38505) (lf 0x5c2605c19058320507e))
        (nd (lf 0x49134410c81d8421d45b) (lf 0x3c96b3897138597108f4)))
    let t16 : NatTree :=
      nd
       (nd
        (nd (lf 0x41d12385491089905198) (lf 0x411823c8761d41a1c88f))
        (nd (lf 0x1d0373c5073c46f384c4) (lf 0x1457a)))
       (nd
        (nd (lf 0x4545b104a7050ab09870) (lf 0x148ad05169))
        (nd (lf 0x45013108e20902a) (lf 0x50a1495091847714441)))
    let t17 : NatTree :=
      nd
       (nd
        (nd (lf 0x4888f3897d1455c) (lf 0x1d8323888d41895054dc))
        (nd (lf 0x3c93b144e4384c205948) (lf 0x1444a1841d0584b)))
       (nd (nd (lf 0x388511d438) (lf 0x41195108b71d14e06152)) (nd (lf 0) (lf 0x384d5104650513e)))
    let t18 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c4af3846c250e6050c8) (lf 0x415201d1501452f))
        (nd (lf 0x108360d4bd) (lf 0x45155384f1)))
       (nd
        (nd (lf 0x410971d121104b006118) (lf 0x450ae384430603541445))
        (nd (lf 0x410d61c4e71446e41c98) (lf 0x258901494510528)))
    let t19 : NatTree :=
      nd
       (nd
        (nd (lf 0x388ad3855a1059705cd7) (lf 0x38491))
        (nd (lf 0x4107c1c49a094e105878) (lf 0x4845d148f811c1e)))
       (nd
        (nd (lf 0x3c93838587) (lf 0x2545f14443098f7050f3))
        (nd (lf 0x3850f1850b144d51c8ca) (lf 0x5018094ba4584405462)))
    let t20 : NatTree :=
      nd
       (nd
        (nd (lf 0x109814141a2551b1083e) (lf 0x1497e10554098440541a))
        (nd (lf 0x1d1514184b3c49238836) (lf 0x419483c899108c3104cf)))
       (nd
        (nd (lf 0x42152104e41d17c0d84b) (lf 0x1d5251d4731040e054e8))
        (nd (lf 0x149904113e3851d1086d) (lf 0x507c)))
    let t21 : NatTree :=
      nd
       (nd
        (nd (lf 0x41169095231d509148db) (lf 0x45870450a83c51d0989e))
        (nd (lf 0x184bf1446f1042c09155) (lf 0x3898d098f2149531456c)))
       (nd
        (nd (lf 0x54450505e) (lf 0x388d91d4cd1d0e6144b8))
        (nd (lf 0x10851411983856a05159) (lf 0x3847a050e3050d6)))
    let t22 : NatTree :=
      nd
       (nd
        (nd (lf 0x41cfb2583210574) (lf 0x1049105d120554441cd7))
        (nd (lf 0x38960) (lf 0x41878098783c4bf454e1)))
       (nd
        (nd (lf 0x410f33c8e21d88719c1e) (lf 0x3c86d09c1c388590944e))
        (nd (lf 0x94c63c86a3845a454a3) (lf 0x488363848a1cd3d144f6)))
    let t23 : NatTree :=
      nd
       (nd
        (nd (lf 0x1051f420351443105895) (lf 0x3c9853c8bb3894f))
        (nd (lf 0xa07d458f211cb309085) (lf 0xa06941cb9144a9)))
       (nd
        (nd (lf 0x3851f18528104af) (lf 0x3c8593c46538422))
        (nd (lf 0x384a71d09b1041d) (lf 0x1456a0943d)))
    let t24 : NatTree :=
      nd
       (nd
        (nd (lf 0x388fc15c1e05d26) (lf 0x1d0ce1c457490b20545b))
        (nd (lf 0x388c13c8ad) (lf 0x4849f3c8c11d55b0903f)))
       (nd
        (nd (lf 0x4145b1d58a1053f) (lf 0x384cc1449241ca205135))
        (nd (lf 0x484741d12b0597b) (lf 0x490a0410750d8f7094da)))
    let t25 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c9993856f1452809021) (lf 0x3846538472450e31442b))
        (nd (lf 0x450ee1d0de05cfb05146) (lf 0x4506b1056a)))
       (nd
        (nd (lf 0x41832415771098d01c04) (lf 0x3c5763891a0518f05182))
        (nd (lf 0x490584502a388640500d) (lf 0x3c4f13c4e41043109527)))
    let t26 : NatTree :=
      nd
       (nd
        (nd (lf 0x410661d01f1099606048) (lf 0x411701d510148e20d02a))
        (nd (lf 0x1d58809c0700c0c) (lf 0x3c4d51c4ef1486a05119)))
       (nd
        (nd (lf 0x148a614899144bf05162) (lf 0x1096009c50090a801409))
        (nd (lf 0x418703c4c4) (lf 0x389651491e00402)))
    let t27 : NatTree :=
      nd
       (nd
        (nd (lf 0x1487f104921446510422) (lf 0x1493c488880942806194))
        (nd (lf 0x3c8513842710971490ce) (lf 0x385280508c1d4e5188fa)))
       (nd
        (nd (lf 0x3c97d38947415751450c) (lf 0x414781d424090f505c67))
        (nd (lf 0x388291d8901449405cec) (lf 0x1c41d1496b0984b0503a)))
    let t28 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c47a) (lf 0x389913898414556108fa))
        (nd (lf 0x4603505478) (lf 0x411463c94f3c849148c5)))
       (nd
        (nd (lf 0x108be385614118f09006) (lf 0x1d0581441d))
        (nd (lf 0x45c40388c31046c) (lf 0x4587b4100d1459209c40)))
    let t29 : NatTree :=
      nd
       (nd
        (nd (lf 0x10864104550517005163) (lf 0x948305066))
        (nd (lf 0x384821d844054d2050eb) (lf 0x4197b3857f0d44e)))
       (nd
        (nd (lf 0x1445a4503f10531) (lf 0x1d0b2144771081b09544))
        (nd (lf 0x41d263c4271d532108ad) (lf 0x90541c52d3c97e05870)))
    let t30 : NatTree :=
      nd
       (nd
        (nd (lf 0x42194389960542d01003) (lf 0x4955b1486d1448605129))
        (nd (lf 0x484571d8781450b104d5) (lf 0x388493c87f3845541462)))
       (nd
        (nd (lf 0x1c4dd1d45f0913005ca2) (lf 0x459133858e1493b09033))
        (nd (lf 0x3c8361d00d1058905075) (lf 0x41cf941cec1d0f0)))
    let t31 : NatTree :=
      nd
       (nd
        (nd (lf 0x45c5018985094bd090e3) (lf 0x411623c56a3887f05577))
        (nd (lf 0x41c672501f1d193) (lf 0x384bc384af1484f09542)))
       (nd
        (nd (lf 0x41119410eb1046e) (lf 0x3c431384081c81410945))
        (nd (lf 0x410a11cc8009506054b6) (lf 0x1d45605d2209015)))
    nd
     (nd
      (nd (nd (nd t0 t1) (nd t2 t3)) (nd (nd t4 t5) (nd t6 t7)))
      (nd (nd (nd t8 t9) (nd t10 t11)) (nd (nd t12 t13) (nd t14 t15))))
     (nd
      (nd (nd (nd t16 t17) (nd t18 t19)) (nd (nd t20 t21) (nd t22 t23)))
      (nd (nd (nd t24 t25) (nd t26 t27)) (nd (nd t28 t29) (nd t30 t31))))

private def cosmoCert5P1 : Bucket4Set where
  depth := 9
  isEmpty := false
  entryBits := 35
  entryMask := 0x7ffffffff
  c1 := 1085562817
  c2 := 780538613
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd
        (nd (lf 0x587126e00430735c00860c4a8010c1182) (lf 0x1a842116e0232f25f8020a2a63002c3849d))
        (nd (lf 0x1a8b9c54b) (lf 0)))
       (nd
        (nd (lf 0x5b9ca26200e49d12b) (lf 0xb0e11b86b0c4a5d0041458f2))
        (nd (lf 0xcc1428b118408504c) (lf 0x850428260010c1198)))
    let t1 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe583290ffcb04025065ce4a18cb49d0b2) (lf 0x1a293a16405ee730e40161c2491d2210984))
        (nd (lf 0x1217392864b4e52234931ca23b84d210984) (lf 0x56dcea2580e49d0b2)))
       (nd
        (nd (lf 0x116b9c943) (lf 0x2c388be))
        (nd (lf 0x5f4a1460c579ca44c804145913) (lf 0xac9084468be285cac)))
    let t2 : NatTree :=
      nd
       (nd
        (nd (lf 0x3eae734f42b142a3c02f69494f) (lf 0x261739a7a490a151e0485ce69e8010c1948))
        (nd (lf 0x3fe50a8f04fca151e01b942a3c008cbc452) (lf 0x3fa50a8f0624a151e06e942a3c0b9285478)))
       (nd
        (nd (lf 0x3fe50a0987dca14130cb94282603728504c) (lf 0x104a173e4c49428260b928504c))
        (nd (lf 0x2804238204f08470409c108e0812428504c) (lf 0x7fe38a054158a1413029108e08016211c10)))
    let t3 : NatTree :=
      nd
       (nd
        (nd (lf 0x27642096041c8412c068a4e24f82021042c) (lf 0xffc71528cd5dceac517b1890e3))
        (nd (lf 0x109394556) (lf 0x19f1890e3)))
       (nd
        (nd (lf 0x7fe5820bc6848422102690844201c210416) (lf 0x3c6728ad818c84221028108237002c38587))
        (nd (lf 0xa9cc4a7808cbc431) (lf 0x3b050babe6848411b82810844204d21046e)))
    let t4 : NatTree :=
      nd
       (nd
        (nd (lf 0x74c8421b4cb108261132285119) (lf 0xac2104c2))
        (nd (lf 0x38e50a23242ca1446455908261037285119) (lf 0x7ec842304ec94288c8b9285119)))
       (nd
        (nd (lf 0xffc71548c0990848d002c3883e) (lf 0x17c50a1562f462516ccf1ca42780e49d0a0))
        (nd (lf 0x35773a01a3452742805c0c4a2d808cbc46f) (lf 0x3be50a15671ca142ac359428558372850ab)))
    let t5 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe58231e12042408409086a27002c38849) (lf 0x1e821086d))
        (nd (lf 0xc814289d008cbc47a) (lf 0x20e420a1e530a143ac020a2c4f0010c1170)))
       (nd
        (nd (lf 0x31b73b0f0478e51168fcdcec3c0c1b9d878) (lf 0x26773b0f06a2e72434485ce4868010c10d6))
        (nd (lf 0xc7dce486802c388b7) (lf 0x25a7288b4078e5213c0c8c4a12002c3841d)))
    let t6 : NatTree :=
      nd
       (nd
        (nd (lf 0x4886251380a9cc23b802c3851d) (lf 0xca72890c794e51218d45ce8a6128285cc9))
        (nd (lf 0x6e50b992086e710b80161c2788010c100d) (lf 0x16250a88a074a15114020a2ab9002c38549)))
       (nd
        (nd (lf 0x23942a2d8041450ee) (lf 0x834a1516ce2942a2d8010c1097))
        (nd (lf 0x34050a8b64e6e743782a108456808cbc57a) (lf 0x3ff1c587b)))
    let t7 : NatTree :=
      nd
       (nd
        (nd (lf 0xee1ca4b2949694477) (lf 0x17b4a23b802c3856a))
        (nd (lf 0x525cea7f803bc94e5) (lf 0x11c694477)))
       (nd
        (nd (lf 0x21d73a2563e4842144485cecab8041450e3) (lf 0x11e4210a20484345640161c4cb002c38554))
        (nd (lf 0x18c50b1d426c6242b80161c46093a210851) (lf 0x10050ba58190a163a81010842898fb9d957)))
    let t8 : NatTree :=
      nd
       (nd (nd (lf 0x14969493b) (lf 0x2f69493b)) (nd (lf 0xa9cc2610010c14c6) (lf 0x189286035)))
       (nd
        (nd (lf 0x1fe31388017c62710008108232837286035) (lf 0x5a942a69080285d2a))
        (nd (lf 0xb0189c40) (lf 0x3ac3138800232f21a8020a2a918010c1d8c)))
    let t9 : NatTree :=
      nd
       (nd
        (nd (lf 0xaa31406a0232f21240161c2c48da2854b1) (lf 0x284d2898417c6280d42e142a58802c38531))
        (nd (lf 0x69ee75528a4b4a26109618a035) (lf 0x8d53b1201006280d417b4a261002c38505)))
       (nd
        (nd (lf 0x7fe5839442b08411680810822d006ba5860) (lf 0x3ff2c14c0))
        (nd (lf 0xac90822d04d21045a) (lf 0xffcb0719c0a9cc49d808cbc41d)))
    let t10 : NatTree :=
      nd
       (nd
        (nd (lf 0x2a650bad0242e71400099082ad008cbc51d) (lf 0x31b73919460ca145648308488700908542d))
        (nd (lf 0x119789e200b0e114800860e1a0010c118f) (lf 0x2f631298c63ee71400841428ac846a9d438)))
       (nd
        (nd (lf 0x674424490cc884892008cbc507) (lf 0x1197895e0105161ec01de4a078010c1ca2))
        (nd (lf 0x12173a026194e522ec22d4ec481e53948bb) (lf 0x7feb1289c45ae7404c7d5ce8098a349d05c)))
    let t11 : NatTree :=
      nd
       (nd
        (nd (lf 0xb173a08e420a155905c94301a84418944e) (lf 0x27e50c06a7dca180d4cb94301abff2c10a5))
        (nd (lf 0x6a3130f6158a180d42a8c4a27010210991) (lf 0x3b050c06a6848425949214301a803bc8457)))
       (nd
        (nd (lf 0x7ff54b120770e511b8c65ce46503e21094f) (lf 0x754e52210a554ea8d804145870))
        (nd (lf 0x3b8729108754e511b88b5ce6b304418902a) (lf 0xcb10829c808cbc528)))
    let t12 : NatTree :=
      nd
       (nd
        (nd (lf 0x41454da) (lf 0x7fe5821c667442445456dce82e0010c1025))
        (nd (lf 0x465e2371d3210561) (lf 0xf20848b696d10910e)))
       (nd
        (nd (lf 0x51a4e447803bc9058) (lf 0x3ce72923434527223c0465e2c900414502a))
        (nd (lf 0xcd1ca48d002c3851f) (lf 0x770e521fc0724e4478041450ae)))
    let t13 : NatTree :=
      nd
       (nd
        (nd (lf 0x31f73a2022c06240fc4e94308c03518906b) (lf 0x6e50c23001051549c0161c27f0010c1ce0))
        (nd (lf 0x34c50c230242e74404020a2a51802c3847a) (lf 0x821380e00ef25344008614048010c1cb4)))
       (nd
        (nd (lf 0x465e2978010c1d22) (lf 0x119792e6530a173b01b94308100e49d134))
        (nd (lf 0x8508472ccd314308114e286102) (lf 0x25050c204200a184080161c25e0010c141a)))
    let t14 : NatTree :=
      nd
       (nd
        (nd (lf 0x832e7464c485ce8c98010c10d8) (lf 0xdf0c48aa808cbc492))
        (nd (lf 0x25442099e1508411dc0810823b9df285d68) (lf 0x5ec6245541f10823b8010c1104)))
       (nd
        (nd (lf 0x38c50a118525a5142c9a5cec4805e28508c) (lf 0x800a142300bdce80902f69450b))
        (nd (lf 0xffc7143b831084a418010c1146) (lf 0x35773b1205f4a1423099dcec4801b109015)))
    let t15 : NatTree :=
      nd
       (nd
        (nd (lf 0x12173b0f04e08472cc2690826201539850b) (lf 0x69108e5984d21046c))
        (nd (lf 0x7fe58396849ca1425c0465ee0f0010c10a1) (lf 0xbb908e598c82104c4)))
       (nd
        (nd (lf 0x41450a3300392722206a1082410c6285081) (lf 0x4263130e04a4e52144529ca428864285081))
        (nd (lf 0x67c6261c0681ca428808cbc49d) (lf 0x35cea0b8010c10e3)))
    let t16 : NatTree :=
      nd
       (nd
        (nd (lf 0x2c5cec552002850e3) (lf 0x26173b1542ac8423e8035ce8058010c1119))
        (nd (lf 0x1f5739acc104a1438c09908272002c38408) (lf 0x419739acc76ca1438c5610847d090b9cd66)))
       (nd
        (nd (lf 0x1c672b83c78ce57078119cae0f04b395c1e) (lf 0x17850a0ea2d4a14284489cae0f008cbc465))
        (nd (lf 0x218214a30ca141d40c1cae0f01210d87b) (lf 0x33c72b83c478e57079ffd52a2f808cbc4e9)))
    let t17 : NatTree :=
      nd
       (nd
        (nd (lf 0x78e57079ff960e64bff2c1445) (lf 0xc99428820b018989e))
        (nd (lf 0x7c42083a04084251c01de48958c92850d8) (lf 0xc1942c25908285104)))
       (nd
        (nd (lf 0x9e90846c817b9d842) (lf 0x232f23f00465e22d0010c1c4d))
        (nd (lf 0x7f0e570780465e243002c38829) (lf 0x1ff960a2d994395c1e)))
    let t18 : NatTree :=
      nd
       (nd
        (nd (lf 0x3d0420b2e6f86255c80161c4c0bff2c1119) (lf 0x232f161800860e648010c1445))
        (nd (lf 0x17b189572) (lf 0xffd6245640465e49e1d4210505)))
       (nd
        (nd (lf 0xa68c4877002c3896b) (lf 0x7fe5821564e6e754582354ea2f80e49c457))
        (nd (lf 0x26173a1a8242e7435022d4ea2f8010c145b) (lf 0xffcb07631ff8e2a2d9a8b9d56e)))
    let t19 : NatTree :=
      nd
       (nd
        (nd (lf 0x16250d012074a1a0240908684480414506b) (lf 0x10050b9c01aca172d01b943404837285cb4))
        (nd (lf 0x29c50d0122fca173802b143404837285ce0) (lf 0x3fa50a316200a1a0240a143404802c384b0)))
       (nd
        (nd (lf 0x7fe58389a36ce525140161c4b00010c103a) (lf 0x4263121c6478e514bc0465e41b00728541a))
        (nd (lf 0x3ff2c1cf9) (lf 0x5884206c00860e960010c18ea)))
    let t20 : NatTree :=
      nd
       (nd
        (nd (lf 0x3ce72933276ca1531893942a6310a085163) (lf 0x412854c6))
        (nd (lf 0x100142a6310a085579) (lf 0x97142a6300e49c474)))
       (nd
        (nd (lf 0x25050a9b83706243d40a9cc47c003bc955b) (lf 0x17c50a9b80dca17630035d2a2f804145c40))
        (nd (lf 0x2584210b245484110c7c9082218010c104c) (lf 0x2a650a9b81aca15370219082219df2854dc)))
    let t21 : NatTree :=
      nd
       (nd
        (nd (lf 0x4748411e87090823d004146035) (lf 0x11e4208f41248410880990823d002c384d0))
        (nd (lf 0xd510823d002c3897d) (lf 0x57108432003bc90a0)))
       (nd
        (nd (lf 0x465e460806b9c40a) (lf 0x3f872929e6f484206c17b4a47c008cbc427))
        (nd (lf 0xbc90840d8bd189033) (lf 0x10c1d5f)))
    let t22 : NatTree :=
      nd
       (nd
        (nd (lf 0x1c9392b012ce5110423942e1a006ba50e6) (lf 0x834a170d0e2942e1a0c73948db))
        (nd (lf 0x7e0a170d0d61428c792bb9d4cd) (lf 0x2c3881b)))
       (nd
        (nd (lf 0x18472895e13ce521b417b4ae0f0010c1183) (lf 0x3ac3132264f862644c849ca4368b33948c5))
        (nd (lf 0x1a07290da0dca172880990827b0010c1cac) (lf 0x12272895e078e510ac0465e4a9802c38472)))
    let t23 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x15399c1e))
        (nd (lf 0x2421a0540232f131025142a310010c1162) (lf 0x2f872891c3586263c8525cea4b03c39448e)))
       (nd
        (nd (lf 0xdf0c4c22002c3843c) (lf 0x642854b6))
        (nd (lf 0x1ff9608949911090cb) (lf 0x2f8728ab884c625318aa1082b799f1894c6)))
    let t24 : NatTree :=
      nd
       (nd
        (nd (lf 0x46a9d01f) (lf 0x34c50ba58668e51390bd8c4a6d0d53944b8))
        (nd (lf 0x38a50a3044f86253685c942e6b802c384a7) (lf 0xfb942e6b9e73944e4)))
       (nd
        (nd (lf 0x7fe58212e684841504989ca49e008cbc55c) (lf 0x828a89c1546240a8220c4857002c38465))
        (nd (lf 0x20850a0fc0232f1390020a2a5d002c38491) (lf 0x490a174b0910c48150351890ae)))
    let t25 : NatTree :=
      nd
       (nd
        (nd (lf 0x168312946130214184220c4a51802c3890a) (lf 0x26773aa4a48ca174b084142c19090b9d510))
        (nd (lf 0x1b8312a4e0d462528cc9942c19008cbc97d) (lf 0xce884aa10010c2118)))
       (nd
        (nd (lf 0xffd6240a9ff960846002c388f4) (lf 0x714a141f80161c22d0010c1cec))
        (nd (lf 0x1d9285d2c) (lf 0x40050a962798841638a8142a588010c2102)))
    let t26 : NatTree :=
      nd
       (nd
        (nd (lf 0x200c4e0e00e49d44b) (lf 0x29850b2904a0a1a0244b0c4e0e02f694985))
        (nd (lf 0x1f573b08828d27512c2a8c4e0e124286809) (lf 0x25c50a1fa34527512c485cec2205f189c1c)))
       (nd
        (nd (lf 0x102104af) (lf 0x32c42095e3088412bc0810844c8010c108c))
        (nd (lf 0x4d2104af) (lf 0x1a6286809)))
    let t27 : NatTree :=
      nd
       (nd
        (nd (lf 0x374a1a0246410847e01321048e) (lf 0x24a42091c2d4a1a0240465e254841285c98))
        (nd (lf 0x7fe38a0d67ec8413d82690847e017b9d423) (lf 0x764a1a02426908452003bc8888)))
       (nd
        (nd (lf 0x3ff2c1cec) (lf 0x3fe50d01204c8413400161c41b0010c1081))
        (nd (lf 0xffcb08408ee1ca2a0808cbc851) (lf 0x408425f491943404815398985)))
    let t28 : NatTree :=
      nd
       (nd
        (nd (lf 0x10c1832) (lf 0x84142cbd82f694576))
        (nd (lf 0xffcb0460868a4e82e0aa210836) (lf 0x104a161c0c91082660010c1159)))
       (nd
        (nd (lf 0x849ca42c808cbc96b) (lf 0xaa3130f675ce521640f9ca42c80414545b))
        (nd (lf 0x2d06261ec279ca22184418987b) (lf 0x2443130f6424e5110dff8e2e200010c1c98)))
    let t29 : NatTree :=
      nd
       (nd
        (nd (lf 0x419738a2e242e7145c01de44478010c1564) (lf 0x1f5738a2e45ae7145c0465e48f002c3887f))
        (nd (lf 0x7fe38c06a300e511e80161c29f80e49d05c) (lf 0x21b9d456)))
       (nd
        (nd (lf 0x31b738a5a5ec6261c02e142c383ff58987b) (lf 0xb272914c3eae7250ca79084a2802c38427))
        (nd (lf 0x40050b0e05ec6261107d5ce296809085018) (lf 0x319738a5a0646261100a9cc2bb004145424)))
    let t30 : NatTree :=
      nd
       (nd
        (nd (lf 0x556e7550017b4a47d00728500d) (lf 0x525a523e899dceaa00010c14b1))
        (nd (lf 0x33a212a884c4e514300b108207002c3857f) (lf 0x5f0e52304a134a47d03c3948c1)))
       (nd
        (nd (lf 0xfd1ca4c803c3944f6) (lf 0x195085544))
        (nd (lf 0xffcb07260e71ca46097c39457a) (lf 0x21410aa882d4a172880a9cc456803bc90ce)))
    let t31 : NatTree :=
      nd
       (nd
        (nd (lf 0x48484707883084aa20a4b9d0c7) (lf 0x7fe38a89c738e5123897908e0f0010c1d2a))
        (nd (lf 0xcc10a16a4a884707855108e0f1da211c1e) (lf 0x2a842383c53462548c9c108e0f08c211c1e)))
       (nd
        (nd (lf 0xed942c38127285870) (lf 0x2b0212a882c4a161c000860a6901d285870))
        (nd (lf 0x2a050b0e0760a161c00a9cc47d00410940f) (lf 0x25c50b0e0368a161c00465e43b006ba501f)))
    let t32 : NatTree :=
      nd
       (nd
        (nd (lf 0x10050c2301686281f402908204003bc90b2) (lf 0xe3142e7c8b418a07d))
        (nd (lf 0x38a50a0663fc6281f42f8c503e802c38431) (lf 0x17a3140fa25ca173e42e8c503e847285033)))
       (nd (nd (lf 0x1ff9608b4808cbc84f) (lf 0x17d2854c0)) (nd (lf 0) (lf 0x1ffac4ababff2c1195)))
    let t33 : NatTree :=
      nd
       (nd
        (nd (lf 0x1882128962b084230c3190822a846a9d0e6) (lf 0x31b739a06556e7340c0161c4c20010c105e))
        (nd (lf 0xc65ce681804145155) (lf 0x7d5ce6818a4b9d12b)))
       (nd
        (nd (lf 0x437390a606c42612c08108456809086030) (lf 0x2fca184601f108456817b9c411))
        (nd (lf 0x82ca184608f1ca4a98010c14b6) (lf 0x2c5ce42981c210829)))
    let t34 : NatTree :=
      nd
       (nd
        (nd (lf 0x1197929e420a144f86d142e1d84a285c3b) (lf 0x16250b8ce170a170ec17b4a41b003bc849f))
        (nd (lf 0x3b650b87645ae750907d5cea120913948e2) (lf 0x37a420a7e5e48414fc485cea12041285c3b)))
       (nd (nd (lf 0x1e221096b) (lf 0x10c115e)) (nd (lf 0) (lf 0x232f125001de422e802c39c10)))
    let t35 : NatTree :=
      nd
       (nd
        (nd (lf 0x2fc7290fe5e8e521fc84142aba808cbc965) (lf 0x4373a05e01051404c0161c2160010c1169))
        (nd (lf 0x8ce521fc020a281f8010c1195) (lf 0xc1942aba821b9d887)))
       (nd
        (nd (lf 0x1aa7291da0484363dc99dcea2d996210960) (lf 0x31b73a8b6340e5109dff8e2e28002c38416))
        (nd (lf 0x32d2720d8485cea2d802c38884) (lf 0x3452720d85c0c4819815398836)))
    let t36 : NatTree :=
      nd
       (nd
        (nd (lf 0x9f0c503e802c384c2) (lf 0x10c1478))
        (nd (lf 0) (lf 0xffcb074b1ff9608b3bff2c10c8)))
       (nd
        (nd (lf 0x3ff2c14c6) (lf 0xffcb05480a68c4ca68010c1462))
        (nd (lf 0x7fe38b0f0370626534579ca2328010c1d12) (lf 0x360e513a40161c48d0010c1878)))
    let t37 : NatTree :=
      nd
       (nd
        (nd (lf 0x3ac3121504f86242a06e94286b008cbc556) (lf 0x84c6281f48a908213802c3850f))
        (nd (lf 0x17b1890a8) (lf 0xb92850d6)))
       (nd
        (nd (lf 0x2b908213856285c4d) (lf 0x25e42084e490a171346b0c4842817b9c820))
        (nd (lf 0x1b23140fa65ca171345710821e0b2b9d496) (lf 0x31250b89a2e4a171340724eaad808cbc56c)))
    let t38 : NatTree :=
      nd
       (nd
        (nd (lf 0x3f4728b0c2fca1437dff960a3c008cbc88d) (lf 0x7e6e745e0c910842c89d2850df))
        (nd (lf 0x802850df) (lf 0xd314286f808cbc477)))
       (nd
        (nd (lf 0xffcb0a02495dce6818ff18a069) (lf 0xd3dce8908c5210472))
        (nd (lf 0x3ff2c1878) (lf 0x1ff960e8901210d84b)))
    let t39 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe5829b84c2e7134c485ce2698010c1520) (lf 0xffcb0735c7d5ce26988f2104d5))
        (nd (lf 0x1aa2104d5) (lf 0xaa1084c085c28507c)))
       (nd
        (nd (lf 0x478e520d8589428330010c10c8) (lf 0x8248421642514281d018394836))
        (nd (lf 0x2c06281a46290842c802c38851) (lf 0x8e90842c8010c1536)))
    let t40 : NatTree :=
      nd
       (nd
        (nd (lf 0x9e908253808cbc4c2) (lf 0xe49d509))
        (nd (lf 0x1a8b9d980) (lf 0x12173b154832e762a9ffac4c25806ba551b)))
       (nd
        (nd (lf 0x715ce273804145878) (lf 0x242e7139c299ca225003bc841d))
        (nd (lf 0x3f050a8b66aee7139c9f94288a0c4109071) (lf 0x3c4420a926a2e734f456108248808cbc91a)))
    let t41 : NatTree :=
      nd
       (nd
        (nd (lf 0xffcb075a0c7dce69e92a21090a) (lf 0xffcb08549ff96104e0010c10fd))
        (nd (lf 0x7fe583a4c556e712686d1428798010c1129) (lf 0x430537095dce24d0010c1c26)))
       (nd
        (nd (lf 0x1ff9610ca1263948ad) (lf 0x698a174a82c5cea39808cbc93b))
        (nd (lf 0x3b050aaee2d4a181203390847a01d286048) (lf 0x37286048)))
    let t42 : NatTree :=
      nd
       (nd
        (nd (lf 0x9086aba8010c2152) (lf 0x10c1d68))
        (nd (lf 0x2f6944bf) (lf 0x8b5cec22002c3855a)))
       (nd
        (nd (lf 0x22a4210da3e48421b4681ca22197c39496b) (lf 0x24e50b93010c8421b4ca84289a8010c2194))
        (nd (lf 0x97142e4c0d149c888) (lf 0x2a050b9304282144d4299ca43b0010c1d26)))
    let t43 : NatTree :=
      nd
       (nd
        (nd (lf 0xd3142804802c38965) (lf 0x10050a012050a140240465e2b5003bc8533))
        (nd (lf 0x26173aa20490a173ec91942804a0cb9d510) (lf 0x3bd73a19c764a1402401de482e002c38991)))
       (nd
        (nd (lf 0x26450b9722e8a172e44610841b002c3894f) (lf 0xcc10a9d017c6281a41f10841b0153984bf))
        (nd (lf 0x3be50b9727586281a45a0c483584418906b) (lf 0x1b072923c2e4a172e484142c25802c38539)))
    let t44 : NatTree :=
      nd
       (nd
        (nd (lf 0x65884238861108471002c38561) (lf 0x471a522b4d3142e700102108e2))
        (nd (lf 0x7d5ce8a8058b9c446) (lf 0xc42120a81348423882354ea8d806ba5438)))
       (nd
        (nd (lf 0x2ab73a29c556e723280465e45d89d28505e) (lf 0x7fe5838684aee723280d884a14006ba5890))
        (nd (lf 0x6e50b89a3eae72328099082450010c10eb) (lf 0x27e50b89a5e48425c4eb9ca2ae003bc9134)))
    let t45 : NatTree :=
      nd
       (nd
        (nd (lf 0x41650b9c05f8e525f46c8c4e2801021087f) (lf 0x60dcea2d923286152))
        (nd (lf 0x7748421fcd090843f8bd189c50) (lf 0x10c2035)))
       (nd
        (nd (lf 0x40050a9802f0a141f83014283f0f9210849) (lf 0x13a50b9c0718a153002f142a60052210427))
        (nd (lf 0x1f242084e04c8423040161c294004145c50) (lf 0x24a4211823fc6271408a90842485f189c50)))
    let t46 : NatTree :=
      nd
       (nd
        (nd (lf 0xffd6263dcd0142819802c3888d) (lf 0))
        (nd (lf 0xff1082bf802c384cf) (lf 0x2c38477)))
       (nd
        (nd (lf 0xca1ca49c124285009) (lf 0xf2084aa10b0189468))
        (nd (lf 0) (lf 0x1ffac4844bff2c10eb)))
    let t47 : NatTree :=
      nd
       (nd
        (nd (lf 0x95dce84d84d210574) (lf 0x31250a2e077ae75424549ca26a802c39cb3))
        (nd (lf 0x7fe58406a7488415d0639ca254802c384c4) (lf 0x228e513540465e285802c3846c)))
       (nd
        (nd (lf 0x1ba50c1382c4a182701a8c4a708010c1167) (lf 0x3fe50c13826c6253840724e867002c38482))
        (nd (lf 0x7e0a1457417b4a456803bc8958) (lf 0x525a522b49214304e0441894e1)))
    let t48 : NatTree :=
      nd
       (nd
        (nd (lf 0x38e50a2ce2cae7418c8308488e002c384e4) (lf 0x7fe5820cc560424470525ce831803bc948b))
        (nd (lf 0x9810a9260232f2664020a2a70802c388fa) (lf 0x33c728856674424470949ca24e82f69441d)))
       (nd
        (nd (lf 0xffcb0846099dce83c8d0394849) (lf 0x31b73a0f20043044e860dce83c81210d4bd))
        (nd (lf 0x758625368485ce83c808cbc541) (lf 0x3ff2c104c)))
    let t49 : NatTree :=
      nd
       (nd
        (nd (lf 0x4cee7642095dcec8408a394492) (lf 0x2dc420a62556e76420081082c4802c388c3))
        (nd (lf 0x113394492) (lf 0x7fe5821be2a4e512480161c4a3802c38455)))
       (nd
        (nd (lf 0x5e48413c468a4e20e81539841d) (lf 0x65a4e20e802c388ad))
        (nd (lf 0x40050a28c79ce51648a81428a3002c388d9) (lf 0xcb10847d004145468)))
    let t50 : NatTree :=
      nd
       (nd
        (nd (lf 0x774841148d090822918e210851) (lf 0x292e7503c02084803002c38597))
        (nd (lf 0x2f0a142940465e2208010c10df) (lf 0x5ed28a50074a1409408108229008cbc8db)))
       (nd
        (nd (lf 0x8cbc899) (lf 0x83908298802c3898d))
        (nd (lf 0x1c938a660232f21b40465e215803bc8836) (lf 0x1ff8e2ca6808cbc8c5)))
    let t51 : NatTree :=
      nd
       (nd (nd (lf 0x14aa9d0e6) (lf 0x4810943d)) (nd (lf 0) (lf 0x465e2470010c107c)))
       (nd
        (nd (lf 0x23a4208624548421440a9cc294008cbc87f) (lf 0))
        (nd (lf 0x6aee76180bc90842880e49d40f) (lf 0x2584208620105161109cdcec300010c1066)))
    let t52 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe38c0fa242e750680465e4710010c113e) (lf 0x7fe58206603927522c715cea0d0010c1c3b))
        (nd (lf 0x10c1c67) (lf 0x1abb9d41a)))
       (nd
        (nd (lf 0xffcb04359ff96083a9fe21098d) (lf 0x12ce521a80724ea68802c38443))
        (nd (lf 0x3ee50a8f077ca172d0cb942a3c0d149d4d1) (lf 0x38e50b96804084147c0465e47c002c38859)))
    let t53 : NatTree :=
      nd
       (nd
        (nd (lf 0x15050a14a82ca144a40e942e130010c1575) (lf 0x21d73a81e274a144a40c8c48098010c118b))
        (nd (lf 0x2fa50a14a0f88470788e90827f080285129) (lf 0x161c432002c38422)))
       (nd
        (nd (lf 0x3390825e046a9d860) (lf 0x190285cb4))
        (nd (lf 0xffea940dc8f1ca20e808cbc945) (lf 0x3072883a0392741600465e476803bc8474)))
    let t54 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe5838764d2e75494921430a9080286152) (lf 0x34c50c2a42b0842234529ca27881021088d))
        (nd (lf 0x764a18548681ca278804145c1c) (lf 0x35773aa4a36ce514745b9ca47e04d21088d)))
       (nd
        (nd (lf 0x7fe38a15c650e5141c6e942e93002c384f6) (lf 0x7fca17498c6dce8a8804145085))
        (nd (lf 0xc65ce8a8837286194) (lf 0xfe9430ca0fab9d151)))
    let t55 : NatTree :=
      nd
       (nd (nd (lf 0x17e39456a) (lf 0x10c1075)) (nd (lf 0x2c384d5) (lf 0)))
       (nd
        (nd (lf 0x162e732002354e81b804146069) (lf 0x1f9b9d588))
        (nd (lf 0xffc7140cc10dce640002c3856f) (lf 0x3f8728a50116a740dc00860e7c8010c1033)))
    let t56 : NatTree :=
      nd
       (nd
        (nd (lf 0xffcb061c1ff9608ae9e7394431) (lf 0x7fe38a9c2636e744b825142c4a8010c197b))
        (nd (lf 0x1e339497e) (lf 0x232f221004842e0c80414607d)))
       (nd
        (nd (lf 0) (lf 0x611ca471008cbc443))
        (nd (lf 0xbf1ca471002c38541) (lf 0x2490841f008cbc859)))
    let t57 : NatTree :=
      nd
       (nd
        (nd (lf 0x2910842484e28505e) (lf 0x2fc72895e54ca1459c4014282f01428505e))
        (nd (lf 0x97908424857210849) (lf 0x31250a0bc0dca1459c00860855909394973)))
       (nd
        (nd (lf 0x2f63132262d062714000860a600010c107e) (lf 0x4f86271402d0c4e28003bc9509))
        (nd (lf 0x11842083a00b0e15d02e8c4e28008cbc8a6) (lf 0x15442083a84c62714063142a5b002c3858e)))
    let t58 : NatTree :=
      nd
       (nd
        (nd (lf 0x22a4209e23e48413c4119ca229008cbc50c) (lf 0x6102151e0035d281b88f2104f1))
        (nd (lf 0x3b87288a44c2e72434a790828e93a2104f1) (lf 0x2fc7288a45e8e511489a5ce277933b9c4ef)))
       (nd
        (nd (lf 0x38e50a9b80dca153700465e27b002c38899) (lf 0x3b050a2bc2cce512500465e4c8002c384af))
        (nd (lf 0x21410a8f03eae7243465a4ea72802c3886d) (lf 0xffcb044e868a4ea7285939446f)))
    let t59 : NatTree :=
      nd
       (nd
        (nd (lf 0x29553b06411aa760c8081082b5002c388a4) (lf 0x1069428ca802c388fc))
        (nd (lf 0x29c50a9b8242e740341b9428b4808cbc4d5) (lf 0x715ce806802c3848e)))
       (nd
        (nd (lf 0x23c72911a07ce510c4020a2819803bc944b) (lf 0x7fe5820fc798842658849ca218808cbc985))
        (nd (lf 0x2f2420aa80232f12fc00860c380010c115d) (lf 0x3577389de640a153701f1082940010c209c)))
    let t60 : NatTree :=
      nd
       (nd
        (nd (lf 0xce884a83002c388e2) (lf 0xd5dce8be106109130))
        (nd (lf 0x191109506) (lf 0xffcb07380cc884a83002c384cc)))
       (nd
        (nd (lf 0x11979270714a161e106942c3c002c3848a) (lf 0x23942c3c00414594d))
        (nd (lf 0x680a17448be1ca42c8041450f5) (lf 0x3f050b0f0680a161e099dce8888a939447a)))
    let t61 : NatTree :=
      nd
       (nd
        (nd (lf 0x35773a1e063ee754c899dce878006ba5832) (lf 0x10c1009))
        (nd (lf 0x26973a1e0242e754c8035ce40a0010c1cfb) (lf 0x3fa50bb1879ce521641e1ca23d0041450a8)))
       (nd
        (nd (lf 0x724ea72802c38971) (lf 0x7fe5840900392711740465e2bb0010c1cb9))
        (nd (lf 0x7feb1297a82484161c68a4e22e802c38945) (lf 0x51a4e22e8010c184b)))
    let t62 : NatTree :=
      nd
       (nd
        (nd (lf 0x10a108249140210492) (lf 0x7fe38b838768841248d51082490b6210492))
        (nd (lf 0x2c3840e) (lf 0x479082490010c10f3)))
       (nd (nd (lf 0x10c2048) (lf 0x8cbc8ad)) (nd (lf 0x10c1577) (lf 0xa7142e910132108be)))
    let t63 : NatTree :=
      nd
       (nd
        (nd (lf 0x29850aa404e6e71374715cec190bd189878) (lf 0x6aee71374485cec190010c1114))
        (nd (lf 0x6e50a1be01ca160c8d5dcec19002c39c1e) (lf 0x40050b8762e06261e1ff960e7d808cbc44a)))
       (nd
        (nd (lf 0x7fe5839724a0a143200465e47d008cbc4b8) (lf 0x64ca154d8a714286408f21049d))
        (nd (lf 0xffc7181a4ea10849b98e21049d) (lf 0x84142a9b0372850c8)))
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

private def cosmoCert5Bad2 : Bucket4Set where
  depth := 5
  isEmpty := false
  entryBits := 20
  entryMask := 0xfffff
  c1 := 367144959
  c2 := 325886781
  s1 := 17
  s2 := 19
  tree :=
    nd
     (nd
      (nd
       (nd (nd (lf 0) (lf 0x3c47738561384cf)) (nd (lf 0x42809410ab) (lf 0x41cb938427)))
       (nd (nd (lf 0x4105e) (lf 0x38965384fe384c4)) (nd (lf 0x41183) (lf 0x450ae41198))))
      (nd
       (nd (nd (lf 0x41cb44118f410a5) (lf 0x4108c)) (nd (lf 0x410d83887f) (lf 0x41cac3c55c38472)))
       (nd
        (nd (lf 0x3885138408) (lf 0x41167385493850f3846e))
        (nd (lf 0x414dc38884) (lf 0x41cf938849384b0)))))
     (nd
      (nd
       (nd
        (nd (lf 0x41162411193890a388c1) (lf 0x39cb338945388fc))
        (nd (lf 0) (lf 0x38836385873849d3848e)))
       (nd
        (nd (lf 0x3886d3851d) (lf 0x4113a3c8e2388e2384f1))
        (nd (lf 0x3c4af41075384af3841d) (lf 0x384cc38492))))
      (nd
       (nd
        (nd (lf 0x454e1385413847a38431) (lf 0x38981))
        (nd (lf 0x3c8ad38597384f638455) (lf 0x3896b38531)))
       (nd
        (nd (lf 0x41d684107e) (lf 0x41009384d53845238443))
        (nd (lf 0x414c03c85939c1038859) (lf 0x39c1e3856f)))))

private def cosmoCert_5 : CosmoStepCert where
  p0 := cosmoCert5P0
  p1 := cosmoCert5P1
  bad2 := cosmoCert5Bad2

private theorem cosmoCert_5_init :
    cosmoCert_5.p0.contains (packCosmo0 0 0 0) = true := rfl

private theorem cosmoCert_5_p0_c0 :
    checkRange (cosmoCert_5.p0.checkBucket (checkP0Entry cosmoDFA_4 cosmoDFA_5 cosmoCert_5))
      256 6 0 = true := rfl
private theorem cosmoCert_5_p0_c1 :
    checkRange (cosmoCert_5.p0.checkBucket (checkP0Entry cosmoDFA_4 cosmoDFA_5 cosmoCert_5))
      256 6 64 = true := rfl
private theorem cosmoCert_5_p0_c2 :
    checkRange (cosmoCert_5.p0.checkBucket (checkP0Entry cosmoDFA_4 cosmoDFA_5 cosmoCert_5))
      256 6 128 = true := rfl
private theorem cosmoCert_5_p0_c3 :
    checkRange (cosmoCert_5.p0.checkBucket (checkP0Entry cosmoDFA_4 cosmoDFA_5 cosmoCert_5))
      256 6 192 = true := rfl
private theorem cosmoCert_5_p0 :
    cosmoCert_5.p0.checkAll (checkP0Entry cosmoDFA_4 cosmoDFA_5 cosmoCert_5) = true := by
  apply Bucket4Set.checkAll_of_checkRange
  have h_0_0 := checkRange_of_halves cosmoCert_5_p0_c0 cosmoCert_5_p0_c1
  have h_0_1 := checkRange_of_halves cosmoCert_5_p0_c2 cosmoCert_5_p0_c3
  exact checkRange_of_halves h_0_0 h_0_1

private theorem cosmoCert_5_p1_c0 :
    checkRange (cosmoCert_5.p1.checkBucket (checkP1Entry cosmoDFA_4 cosmoDFA_5 cosmoCert_5))
      512 6 0 = true := rfl
private theorem cosmoCert_5_p1_c1 :
    checkRange (cosmoCert_5.p1.checkBucket (checkP1Entry cosmoDFA_4 cosmoDFA_5 cosmoCert_5))
      512 6 64 = true := rfl
private theorem cosmoCert_5_p1_c2 :
    checkRange (cosmoCert_5.p1.checkBucket (checkP1Entry cosmoDFA_4 cosmoDFA_5 cosmoCert_5))
      512 6 128 = true := rfl
private theorem cosmoCert_5_p1_c3 :
    checkRange (cosmoCert_5.p1.checkBucket (checkP1Entry cosmoDFA_4 cosmoDFA_5 cosmoCert_5))
      512 6 192 = true := rfl
private theorem cosmoCert_5_p1_c4 :
    checkRange (cosmoCert_5.p1.checkBucket (checkP1Entry cosmoDFA_4 cosmoDFA_5 cosmoCert_5))
      512 6 256 = true := rfl
private theorem cosmoCert_5_p1_c5 :
    checkRange (cosmoCert_5.p1.checkBucket (checkP1Entry cosmoDFA_4 cosmoDFA_5 cosmoCert_5))
      512 6 320 = true := rfl
private theorem cosmoCert_5_p1_c6 :
    checkRange (cosmoCert_5.p1.checkBucket (checkP1Entry cosmoDFA_4 cosmoDFA_5 cosmoCert_5))
      512 6 384 = true := rfl
private theorem cosmoCert_5_p1_c7 :
    checkRange (cosmoCert_5.p1.checkBucket (checkP1Entry cosmoDFA_4 cosmoDFA_5 cosmoCert_5))
      512 6 448 = true := rfl
private theorem cosmoCert_5_p1 :
    cosmoCert_5.p1.checkAll (checkP1Entry cosmoDFA_4 cosmoDFA_5 cosmoCert_5) = true := by
  apply Bucket4Set.checkAll_of_checkRange
  have h_0_0 := checkRange_of_halves cosmoCert_5_p1_c0 cosmoCert_5_p1_c1
  have h_0_1 := checkRange_of_halves cosmoCert_5_p1_c2 cosmoCert_5_p1_c3
  have h_0_2 := checkRange_of_halves cosmoCert_5_p1_c4 cosmoCert_5_p1_c5
  have h_0_3 := checkRange_of_halves cosmoCert_5_p1_c6 cosmoCert_5_p1_c7
  have h_1_0 := checkRange_of_halves h_0_0 h_0_1
  have h_1_1 := checkRange_of_halves h_0_2 h_0_3
  exact checkRange_of_halves h_1_0 h_1_1

private theorem cosmoCert_5_p2 :
    cosmoCert_5.bad2.checkAll (checkP2Entry cosmoDFA_4 cosmoCert_5) = true := rfl

private theorem cosmoCert_5_check :
    cosmoCert_5.check cosmoDFA_4 cosmoDFA_5 = true :=
  CosmoStepCert.check_of_parts cosmoCert_5_init cosmoCert_5_p0
    cosmoCert_5_p1 cosmoCert_5_p2

/-- Day-5 inclusion step: every atomic factor of `audioactive u` for
`u ∈ cosmoDFA_4` (`u ∈ DayOne`) is accepted by `cosmoDFA_5`. -/
theorem cosmoStep_5_sound (u v : List Sym)
    (hu : cosmoDFA_4.acceptsNat (u.map fun a ↦ a.toFin.val) = true)
    (hu_day : u ∈ DayOne) (hv : IsAtomicFactor v (audioactive u)) :
    cosmoDFA_5.acceptsNat (v.map fun a ↦ a.toFin.val) = true :=
  CosmoStepCert.sound cosmoDFA_4 cosmoDFA_5 cosmoCert_5 cosmoCert_5_check
    rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    u v hu hu_day hv

end

end Papers.arxiv_2409_20341

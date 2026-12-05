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

public import Papers.arxiv_2409_20341.CosmoDFAs2

/-!
# Cosmological Step Certificates (Day 7)

Kernel-verified `CosmoStepCert` inclusion proofs for Day 7
of Section 3.3 of `arXiv:2409.20341`.

## Main results

- `cosmoStep_7_sound`: atomic factors of `audioactive u` for `u ∈ D_6` lie in `D_7`.
-/

namespace Papers.arxiv_2409_20341

public section

private abbrev nd := NatTree.node
private abbrev lf := NatTree.leaf
private def cosmoCert7P0 : Bucket4Set where
  depth := 9
  isEmpty := false
  entryBits := 20
  entryMask := 0xfffff
  c1 := 1604470771
  c2 := 600396183
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd (nd (lf 0x411a038581) (lf 0x10a0d09482)) (nd (lf 0x9900) (lf 0x41c7a3c9ad3c59f3883f)))
       (nd (nd (lf 0x45c40) (lf 0x384691444e0d1aa09858)) (nd (lf 0x1d612149f3) (lf 0)))
    let t1 : NatTree :=
      nd
       (nd
        (nd (lf 0x185d80a1b709874051d1) (lf 0x4594e05d1b))
        (nd (lf 0x1d019148080d56405161) (lf 0x41114)))
       (nd (nd (lf 0x3c8a20983c) (lf 0x1ca3c14a47)) (nd (lf 0x454513c42410414) (lf 0x3c62b1d4cf)))
    let t2 : NatTree :=
      nd
       (nd
        (nd (lf 0x422324207a3883110581) (lf 0x3862a090d60549d))
        (nd (lf 0x491873c808389e5) (lf 0x414c01d5cc1cc89149ad)))
       (nd
        (nd (lf 0x41cf73c9670d12c0541e) (lf 0x148be095d3094ac3ca47))
        (nd (lf 0x45516) (lf 0x3845b25462)))
    let t3 : NatTree :=
      nd
       (nd
        (nd (lf 0x38a1c1d6201d0eb10645) (lf 0x41d7741c503c44e1d00b))
        (nd (lf 0x384771d8970d09109458) (lf 0)))
       (nd
        (nd (lf 0x421061d5e81d0b3148a2) (lf 0x495b14214d38435))
        (nd (lf 0x14424) (lf 0x490ac1462b)))
    let t4 : NatTree :=
      nd
       (nd
        (nd (lf 0x41d1b3c640388e01d1fd) (lf 0x461b7458744217041011))
        (nd (lf 0x14855) (lf 0x1d1460952306106)))
       (nd
        (nd (lf 0x1cc9010a06105f805c50) (lf 0x39c0e))
        (nd (lf 0x1d84a1c8121046114475) (lf 0x1d6431d10e)))
    let t5 : NatTree :=
      nd
       (nd (nd (lf 0x458581040d0d525) (lf 0x1d5ef148a910a220607a)) (nd (lf 0x5cdc054c0) (lf 0)))
       (nd (nd (lf 0x4512b3859a054f8) (lf 0x1d082)) (nd (lf 0x384ee) (lf 0x45482)))
    let t6 : NatTree :=
      nd
       (nd
        (nd (lf 0x14640108e0) (lf 0x3c8a93859338454051a0))
        (nd (lf 0x18a25099da05c7a) (lf 0x1c57e05d5a05009)))
       (nd (nd (lf 0x458e5250f5108a8) (lf 0x4144911c0e05d92)) (nd (lf 0) (lf 0x41d79)))
    let t7 : NatTree :=
      nd
       (nd
        (nd (lf 0x454ac41c8105c81) (lf 0))
        (nd (lf 0x4556305d3e05114) (lf 0x485833c8901d0ac1c890)))
       (nd (nd (lf 0x4101f3c8551c59a0d95d) (lf 0)) (nd (lf 0x104ee) (lf 0x4149d384700945109043)))
    let t8 : NatTree :=
      nd
       (nd
        (nd (lf 0x1d4ef18509) (lf 0x4587f3c852149b0))
        (nd (lf 0x484f04124c05de3) (lf 0x1494014532)))
       (nd
        (nd (lf 0x1464a108ea) (lf 0x450d6385851c438))
        (nd (lf 0x49493095d605876) (lf 0x1d119090e8)))
    let t9 : NatTree :=
      nd
       (nd
        (nd (lf 0x45863) (lf 0x188fb054f4))
        (nd (lf 0x41437388181040809c07) (lf 0x3c498108961048805ca0)))
       (nd
        (nd (lf 0x3c9be1d16d1c95118595) (lf 0x51d5))
        (nd (lf 0x421501d50b) (lf 0x1d1dd0544c0503e)))
    let t10 : NatTree :=
      nd
       (nd (nd (lf 0x3853f) (lf 0x458e13c4a61d471)) (nd (lf 0x1d4e1) (lf 0x3889638823384881446d)))
       (nd (nd (lf 0) (lf 0x4207e4508d1c9cf05d9d)) (nd (lf 0x1c631055f1) (lf 0x14435)))
    let t11 : NatTree :=
      nd
       (nd (nd (lf 0x149f6099f2061c705068) (lf 0)) (nd (lf 0x1c4461485f10818415c0) (lf 0x1d0b7)))
       (nd (nd (lf 0x149be) (lf 0x3c9403c53210522)) (nd (lf 0x3c9b0) (lf 0x3c4c238a34)))
    let t12 : NatTree :=
      nd
       (nd (nd (lf 0x3c475) (lf 0)) (nd (lf 0x384571d0f11c97b0902a) (lf 0x1c6380d4c6)))
       (nd
        (nd (lf 0x411d5) (lf 0x148c91050d))
        (nd (lf 0x4144c4103e1d966) (lf 0x1d4781c600055c0051b2)))
    let t13 : NatTree :=
      nd
       (nd (nd (lf 0x1d5041851e10937098e1) (lf 0x384ab)) (nd (lf 0x41ccb2589714a35108c7) (lf 0)))
       (nd (nd (lf 0x3ca3605e30) (lf 0x384731c574148664845d)) (nd (lf 0x3860a) (lf 0x1d4151d12e)))
    let t14 : NatTree :=
      nd
       (nd
        (nd (lf 0x987f) (lf 0x49184410681d04d0d18a))
        (nd (lf 0x410da388c710457) (lf 0x421574111f1d5120524c)))
       (nd (nd (lf 0x3c49f) (lf 0x38538)) (nd (lf 0) (lf 0x1890210a34104ff)))
    let t15 : NatTree :=
      nd
       (nd
        (nd (lf 0x389621d5661cc231c93c) (lf 0x3c8c914a27104ab))
        (nd (lf 0x1d13541103) (lf 0x5c5305437)))
       (nd
        (nd (lf 0x1d52e) (lf 0x104730d99905596))
        (nd (lf 0x1c6461060a050d1) (lf 0x450321d1900615006029)))
    let t16 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c59838a1d09430454c3) (lf 0x3852f3840809510060f3))
        (nd (lf 0x389ad1d1a3) (lf 0x494e1388cd)))
       (nd
        (nd (lf 0x1cdcd149ca091aa05858) (lf 0x1da3e1864a))
        (nd (lf 0x901305d1d) (lf 0x1d4990905a)))
    let t17 : NatTree :=
      nd
       (nd
        (nd (lf 0x3892138513090e6) (lf 0x1d445145d810591))
        (nd (lf 0x188dd1448805e19) (lf 0x484460a1a50956406147)))
       (nd
        (nd (lf 0x3c5221d614) (lf 0x10967))
        (nd (lf 0x41d9d4108a105c905de1) (lf 0x38424259601440905d01)))
    let t18 : NatTree :=
      nd
       (nd
        (nd (lf 0x41cfa10a1d09084) (lf 0x385911052f419cc05c20))
        (nd (lf 0x3c4881c9e9109ad05474) (lf 0x3ca0c38808255281d941)))
       (nd
        (nd (lf 0x1d07d109e5104b0) (lf 0x1c81a099480912c05d0f))
        (nd (lf 0x491dd4104f385c90502e) (lf 0x41108)))
    let t19 : NatTree :=
      nd
       (nd (nd (lf 0x1c54f1092100402) (lf 0x1d099189f6104cc0d9f2)) (nd (lf 0x98f4) (lf 0)))
       (nd (nd (lf 0x14522) (lf 0x189be)) (nd (lf 0x388db1d0d1) (lf 0x4505310424)))
    let t20 : NatTree :=
      nd
       (nd (nd (lf 0x3896e) (lf 0x450e6421fe3c8d53c433)) (nd (lf 0x42147388fe) (lf 0x3c45710855)))
       (nd (nd (lf 0x5cde) (lf 0x145ed0547b)) (nd (lf 0x41e2841d013c4ff05e2e) (lf 0x38598)))
    let t21 : NatTree :=
      nd
       (nd
        (nd (lf 0x61573c4ab059cc) (lf 0x49566149370952505cfa))
        (nd (lf 0x3c43b389c2) (lf 0x41d1d3ca501d0d818a35)))
       (nd (lf 0) (nd (lf 0x4119b) (lf 0x45510420f3184c8)))
    let t22 : NatTree :=
      nd
       (nd (nd (lf 0x1d1c61096e) (lf 0x3c937148d5094c3)) (nd (lf 0x108fe) (lf 0x458f414457)))
       (nd (nd (lf 0x3ca27) (lf 0x3c618)) (nd (lf 0x4912e144ff090ed) (lf 0x492131cdf0145df10598)))
    let t23 : NatTree :=
      nd
       (nd (nd (lf 0x41d0f1d0ca1c8ae144ab) (lf 0x41c2f)) (nd (lf 0x18890109c2) (lf 0x4102e14a50)))
       (nd (nd (lf 0x104c5) (lf 0x995d)) (nd (lf 0x45084) (lf 0x1d6371d229)))
    let t24 : NatTree :=
      nd
       (nd
        (nd (lf 0x384442503d1495e109b0) (lf 0x3c8e03852414509))
        (nd (lf 0x4857e1d1c00a10605120) (lf 0x384b4148a709495091ae)))
       (nd (nd (lf 0x4102b3c57a1d41e1d010) (lf 0x14a06148df)) (nd (lf 0x4211a) (lf 0x1c98b1486f)))
    let t25 : NatTree :=
      nd
       (nd
        (nd (lf 0x411273c8c4) (lf 0x454bb418631494210994))
        (nd (lf 0x418d3384981cdb510436) (lf 0x421363c52610a4b)))
       (nd (nd (lf 0x458b9145dc) (lf 0x4859a1095c)) (nd (lf 0x4606541dd01d064) (lf 0x49154)))
    let t26 : NatTree :=
      nd
       (nd
        (nd (lf 0x495ef10444) (lf 0x3c94210524))
        (nd (lf 0x41463384361d56f1d448) (lf 0x38a4b1c4f0104b406201)))
       (nd (nd (lf 0x41dde3c5dc1457a0d1af) (lf 0x50da)) (nd (lf 0x1096a) (lf 0x4150b05c94)))
    let t27 : NatTree :=
      nd
       (nd
        (nd (lf 0x4541e) (lf 0x3ca060d1cb06175))
        (nd (lf 0x39cb51d6331049805086) (lf 0x519b3c86f1d42c10578)))
       (nd (nd (lf 0x1ca41) (lf 0x41c9b09d76)) (nd (lf 0x1c5c3) (lf 0x41c2b3c95e)))
    let t28 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x388831458105c2b)) (nd (lf 0x25a21094c605c9b) (lf 0)))
       (nd (nd (lf 0x4147b108c90d4ac) (lf 0x941e)) (nd (lf 0x494cf) (lf 0x3c4140564e)))
    let t29 : NatTree :=
      nd
       (nd (nd (lf 0x1d18414565) (lf 0x1c63a)) (nd (lf 0) (lf 0x11de205463)))
       (nd
        (nd (lf 0x451ae3c58f1d9681d14c) (lf 0x4610639cbc14a1b05dde))
        (nd (lf 0x385711c54b0550b) (lf 0)))
    let t30 : NatTree :=
      nd
       (nd
        (nd (lf 0x421753c5651d530) (lf 0x4962010883))
        (nd (lf 0x1d8ce0623205e2405cfd) (lf 0x4108639de209448)))
       (nd (nd (lf 0x45d76) (lf 0x490b3488903ca1b0d83c)) (nd (lf 0x450dc) (lf 0x14414)))
    let t31 : NatTree :=
      nd
       (nd
        (nd (lf 0x388c91da021860e05863) (lf 0x5127))
        (nd (lf 0x41c9405197) (lf 0x1ce481c505058d3)))
       (nd
        (nd (lf 0x3c46d1c45d1458f09999) (lf 0xd900))
        (nd (lf 0x414743c58110571) (lf 0xd48205dd0)))
    let t32 : NatTree :=
      nd
       (nd (nd (lf 0x3c52f1d213) (lf 0x1c5a2)) (nd (lf 0x3c8cd1d5b1) (lf 0x38558104f60912b)))
       (nd (nd (lf 0x388be384b010a1c) (lf 0x511c)) (nd (lf 0x109ac1047709421) (lf 0x1ca2f1462c)))
    let t33 : NatTree :=
      nd
       (nd
        (nd (lf 0x389ba108310617005011) (lf 0x41d15384cc1d6051062a))
        (nd (lf 0x3894a1d54e) (lf 0x14441)))
       (nd
        (nd (lf 0x3c8091c42714967) (lf 0x14887))
        (nd (lf 0x1c8ec094e5090d705cba) (lf 0x3c8791d028105821045b)))
    let t34 : NatTree :=
      nd
       (nd
        (nd (lf 0x1452f) (lf 0x4948c41de13c5d809d8e))
        (nd (lf 0x4913d1da21148cd094bb) (lf 0x3c441491ce105580501f)))
       (nd
        (nd (lf 0x1d23d1d116108be) (lf 0x3c88710469))
        (nd (lf 0x1c47c051ee) (lf 0x3c409385820956300001)))
    let t35 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c9ca1d86e14433109ba) (lf 0))
        (nd (lf 0x389ac1c9861094a10823) (lf 0x41e2e418f93c62c09091)))
       (nd
        (nd (lf 0x491ea1480905449) (lf 0x3c4f2384f61c4d0098e5))
        (nd (lf 0) (lf 0x4909a14879051d2)))
    let t36 : NatTree :=
      nd
       (nd
        (nd (lf 0x1d03d104700d053) (lf 0))
        (nd (lf 0x495ab385890614d) (lf 0x41e1941cdc3ca251448e)))
       (nd
        (nd (lf 0x385c11055f05d77) (lf 0x4916d3c64f))
        (nd (lf 0x495733c4ad058f9) (lf 0x41cba1cc671c859051bd)))
    let t37 : NatTree :=
      nd
       (nd
        (nd (lf 0x1d5f94111c1c4d714609) (lf 0x418583c9f61045401409))
        (nd (lf 0x3c8e21d8631447209060) (lf 0)))
       (nd
        (nd (lf 0x3c50c384c51d8e518618) (lf 0x389b31041c))
        (nd (lf 0x38615) (lf 0x389431d13909516)))
    let t38 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c609) (lf 0x1d17f1c555))
        (nd (lf 0x418763c4721c5c510589) (lf 0x4952d1d64414a25)))
       (nd (nd (lf 0x3896a105c1) (lf 0x3841c1464f)) (nd (lf 0x1cda91c58d1459805426) (lf 0x1d0d7)))
    let t39 : NatTree :=
      nd
       (nd
        (nd (lf 0x459483855f0994e05d15) (lf 0x3c5ed055d9050a4))
        (nd (lf 0x1d0f31c4c9148e2) (lf 0x109a7)))
       (nd
        (nd (lf 0x1450c) (lf 0x3c48e388551859a109b3))
        (nd (lf 0x3c5f710615) (lf 0x45d8e41c2010943)))
    let t40 : NatTree :=
      nd
       (nd (nd (lf 0x490f1410fc38604144c2) (lf 0x1895e)) (nd (lf 0x495b645448) (lf 0x41cfd)))
       (nd (nd (lf 0x411eb1c5a6) (lf 0)) (nd (lf 0x2584a1d0391c40f10593) (lf 0x108c105ccb)))
    let t41 : NatTree :=
      nd
       (nd
        (nd (lf 0x148fb1053f) (lf 0x389f6144a605d9e))
        (nd (lf 0x1c4b60d9f5050bd) (lf 0x4918c411973c5bf38578)))
       (nd
        (nd (lf 0x48553) (lf 0x389be185dc145950946a))
        (nd (lf 0x38907108a50d07a05085) (lf 0x1d960)))
    let t42 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c8fb10604) (lf 0x49049389941485209032))
        (nd (lf 0x41e3f1d1fa095d7) (lf 0x459981d528)))
       (nd (nd (lf 0) (lf 0x41d971083f3895c10585)) (nd (lf 0x4856c388a510435) (lf 0x5103)))
    let t43 : NatTree :=
      nd
       (nd
        (nd (lf 0x495f91d04709c4000805) (lf 0x3c8df109f6))
        (nd (lf 0x185260511f) (lf 0x388c1145bf14498)))
       (nd
        (nd (lf 0x4102a1d5441d41d) (lf 0x607e3c8a7145f7109be))
        (nd (lf 0x3c509109070d0dc) (lf 0x389b0)))
    let t44 : NatTree :=
      nd
       (nd (nd (lf 0x5c1741d9e411bd18581) (lf 0x410a41461a)) (nd (lf 0) (lf 0x410bd149b80502a)))
       (nd (nd (lf 0x10962) (lf 0x108081d60f)) (nd (lf 0x3c9021060b104e405607) (lf 0x410853c5d4)))
    let t45 : NatTree :=
      nd
       (nd
        (nd (lf 0x384f21c5bb14a0c1089e) (lf 0x1d13d185651451e))
        (nd (lf 0x388901c583099980917c) (lf 0x5e3f05623)))
       (nd
        (nd (lf 0x1449f0908d4549505d97) (lf 0x105380524d))
        (nd (lf 0x4905e389671d45c) (lf 0x3852a)))
    let t46 : NatTree :=
      nd
       (nd (nd (lf 0x3889e1d22d095980918a) (lf 0x3c51e1d4e9050fc)) (nd (lf 0x25019) (lf 0x3c5df)))
       (nd (nd (lf 0x9152) (lf 0x1d4b1054d2051eb)) (nd (lf 0x14902) (lf 0x484b2145d4144ad)))
    let t47 : NatTree :=
      nd
       (nd (nd (lf 0x104f2) (lf 0x9863)) (nd (lf 0x3860b384e410890095ec) (lf 0x450d73c9f3)))
       (nd
        (nd (lf 0x1ce3914a360d8b9) (lf 0x3c9b83c8be1059a00c0c))
        (nd (lf 0x3c61a095b4) (lf 0x1052a)))
    let t48 : NatTree :=
      nd
       (nd
        (nd (lf 0x41de3494714108014969) (lf 0x1d09a184c2108db105f4))
        (nd (lf 0x4194118940) (lf 0x1d1ea1086b051720504b)))
       (nd (nd (lf 0x3c5851c51809111) (lf 0)) (nd (lf 0x41d170d0e8) (lf 0x3c435389bc1c86f10425)))
    let t49 : NatTree :=
      nd
       (nd
        (nd (lf 0x1d48c184a6105d8061fe) (lf 0x490473c5a109006))
        (nd (lf 0x41c533c85f384a31d1ce) (lf 0x148dd098d9)))
       (nd
        (nd (lf 0x38a1010887) (lf 0x3880938522))
        (nd (lf 0x1cd881c56c1040906156) (lf 0x410d105e28)))
    let t50 : NatTree :=
      nd
       (nd (nd (lf 0x385d8) (lf 0)) (nd (lf 0x504f) (lf 0x3c8dd108cd0d5d7)))
       (nd
        (nd (lf 0x461a5388871458505c2f) (lf 0x41e30094a1))
        (nd (lf 0x384091d1340951109103) (lf 0x1459f1d462109bc)))
    let t51 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c64a388ea10513090af) (lf 0x1c9a4145a105d7201c04))
        (nd (lf 0x104a3) (lf 0x384252542c01003)))
       (nd (nd (lf 0x10a10) (lf 0x4502a3886b1080905d3a)) (nd (lf 0x385f41d56b) (lf 0x3c969)))
    let t52 : NatTree :=
      nd
       (nd (nd (lf 0x494e9414f41d8e7) (lf 0x1d5b909053)) (nd (lf 0x458d941ca0) (lf 0x1d1870910a)))
       (nd (nd (lf 0x188c9105ed051db) (lf 0x388560901b)) (nd (lf 0x1057d) (lf 0x42156384ff1d511)))
    let t53 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x1489e10a170d8e10948c))
        (nd (lf 0x1d93b1d52d) (lf 0x385fb1d1ff455d610472)))
       (nd
        (nd (lf 0x411723c9a83c59a25968) (lf 0x421c74506014618104aa))
        (nd (lf 0x144c805108) (lf 0x5d79)))
    let t54 : NatTree :=
      nd
       (nd
        (nd (lf 0x41d7238937255301d949) (lf 0x3c89e38a17055a3))
        (nd (lf 0x3ca35) (lf 0x389a7384721d5ab05941)))
       (nd
        (nd (lf 0x41d3a1d0f5) (lf 0x3c866384aa10856))
        (nd (lf 0x3c4c81d493185d4) (lf 0x1d57305d17)))
    let t55 : NatTree :=
      nd
       (nd
        (nd (lf 0x454a1385ed) (lf 0x3850d144f2))
        (nd (lf 0x3857d1443b) (lf 0x4551114890105fb0d5ec)))
       (nd (nd (lf 0x41cde149a81459a) (lf 0)) (nd (lf 0) (lf 0xd5b40508a)))
    let t56 : NatTree :=
      nd
       (nd
        (nd (lf 0x4917f450111c545) (lf 0x41cd4411d13848b))
        (nd (lf 0x49644388a81c5fc108a7) (lf 0x41c6441448)))
       (nd (nd (lf 0x385331cd29108df050bf) (lf 0)) (nd (lf 0x41e2411cb51086f) (lf 0x4858d4203a)))
    let t57 : NatTree :=
      nd
       (nd (nd (lf 0x1d88f) (lf 0)) (nd (lf 0x5559) (lf 0x251ff099f5)))
       (nd (nd (lf 0x415a31cc2d10595) (lf 0)) (nd (lf 0xd516) (lf 0x1d4b90907a)))
    let t58 : NatTree :=
      nd
       (nd
        (nd (lf 0x3840d1d01109d31) (lf 0x1cce3148e01048b091e7))
        (nd (lf 0x3c595) (lf 0x1d5b60d9da)))
       (nd (nd (lf 0x3859510533) (lf 0x91af)) (nd (lf 0x1c626) (lf 0x1d0490995b09834)))
    let t59 : NatTree :=
      nd
       (nd
        (nd (lf 0x388df385f8148c4091cb) (lf 0x4141e0d94e05016))
        (nd (lf 0x3886f384611d18c420b8) (lf 0x1452605e1e05cf7)))
       (nd (nd (lf 0x388a71d1c40906c) (lf 0x1c553)) (nd (lf 0x1d15406809) (lf 0x90dc05de6)))
    let t60 : NatTree :=
      nd
       (nd (nd (lf 0x496051d4ce05208) (lf 0x3859c)) (nd (lf 0x3c9c8189ad1483f) (lf 0)))
       (nd (nd (lf 0x144690d5d3) (lf 0)) (nd (lf 0x4507a38414250eb1d834) (lf 0x10492060b805080)))
    let t61 : NatTree :=
      nd
       (nd
        (nd (lf 0x38a06385801051e) (lf 0x3c60e))
        (nd (lf 0x1d23b0509c) (lf 0x3c4771c40a1482311c22)))
       (nd (nd (lf 0x4552309242) (lf 0x3c9e438a22)) (nd (lf 0x38a0d1da1f1c4b21862b) (lf 0x485a2)))
    let t62 : NatTree :=
      nd
       (nd
        (nd (lf 0x386453851e05cd4) (lf 0x1059c09011))
        (nd (lf 0x41e1e149c805c6405448) (lf 0x41d3e3c82339c22)))
       (nd
        (nd (lf 0x256141ce03091e0) (lf 0x4506c0502b))
        (nd (lf 0x4220141de60603a) (lf 0x428090611a)))
    let t63 : NatTree :=
      nd
       (nd
        (nd (lf 0x41d92411db3c46910580) (lf 0x1da494923d1ca111460e))
        (nd (lf 0x4595b4583406136) (lf 0x4886f38492189f314477)))
       (nd
        (nd (lf 0x41d5a410093c83f) (lf 0x149e411cbc098b905216))
        (nd (lf 0x45d31) (lf 0x1d05e1c8420a065)))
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

private def cosmoCert7P1 : Bucket4Set where
  depth := 9
  isEmpty := false
  entryBits := 35
  entryMask := 0x7ffffffff
  c1 := 1643611293
  c2 := 1622657409
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd
        (nd (lf 0x7feb133b46bee7169817142e7b802c384b4) (lf 0x32a3128902446261d01d54ea160010c2175))
        (nd (lf 0x14293aae65aca173dc1c8c4c7080f10d9da) (lf 0xdb0c4aeb0e71898e1)))
       (nd
        (nd (lf 0xf978af409da528940161c453a001091e0) (lf 0x8adce2a7839189053))
        (nd (lf 0x5870bb001f2f232460dce2a787eb9d0ac) (lf 0x1064208e601f2f25780161c2770010c1114)))
    let t1 : NatTree :=
      nd
       (nd
        (nd (lf 0x26a93abde44c424908260c50329410851db) (lf 0x7feb131c249c424780091cc4f9802c38470))
        (nd (lf 0x46821248403127455003e5e2ee007cbc58f) (lf 0xf250bbc20cc8425b807886c708010c102a)))
       (nd
        (nd (lf 0xffcb07190cf108272002c38461) (lf 0xaa14288e07eb9d22d))
        (nd (lf 0x840a14470769ca25580f10d091) (lf 0x12a2120b43f0e513080a8c480881239859a)))
    let t2 : NatTree :=
      nd
       (nd
        (nd (lf 0x2c250c2a0194a185400c942e10004145834) (lf 0x15e50c2a014c84236c035d2a1600414506c))
        (nd (lf 0x33e312a46140a1634d0c5ce6da802c38492) (lf 0x1c8c4ca70010c2201)))
       (nd
        (nd (lf 0x344a15124091cc4df007cbc887) (lf 0x7fe38aa200105161fd0a10831503e285c2f))
        (nd (lf 0x1c0728b0a440e5161474908475003bc9154) (lf 0x58713ca052e760d00161c4d9802c38538)))
    let t3 : NatTree :=
      nd
       (nd
        (nd (lf 0x10c1e2e) (lf 0x7a42083809da523ec03e5e51a8010c11eb))
        (nd (lf 0x2c385c1) (lf 0xffc7152080161c4648010c1d97)))
       (nd
        (nd (lf 0x1d57388f809da514980161c4118010c1876) (lf 0x4c8410340161c5030010c1474))
        (nd (lf 0x7fe583c502a4a17191ff9610830010c1858) (lf 0x1a250b3980043052740e5ce8140010c15c0)))
    let t4 : NatTree :=
      nd
       (nd
        (nd (lf 0x46373a1043c2e7618c411084d8070b9ce03) (lf 0x7e7290a44dc6246b8b41430b81102109b0))
        (nd (lf 0x5870c8a3aae741f4199084d8111b9d863) (lf 0x34773b0c6194a185c003e5e4f2003bc886f)))
       (nd
        (nd (lf 0x10250a10a03127588003e5e4f9803bc95ef) (lf 0x2262128b00eaa74064eb942842802c384a3))
        (nd (lf 0x218286e03127461c0161c4438010c1ca0) (lf 0x28e50a3a23008421541c10842a807cbc8a7)))
    let t5 : NatTree :=
      nd
       (nd
        (nd (lf 0x2973a83a0105140a80161c50b802c3859c) (lf 0x10c2232))
        (nd (lf 0x1fe50c26c122e740e4199084f2804146106) (lf 0x828a0226aee76808a554ea980041454c3)))
       (nd
        (nd (lf 0x44850ba36840a17740d88848be0f2b9d966) (lf 0x7feb120a60b8a1746c9b8c4aeb003bc95ab))
        (nd (lf 0x1064211501e4a1746c0161c27b0010c1e3f) (lf 0x41a72940c80ca1746cb9942ee8004145d31)))
    let t6 : NatTree :=
      nd
       (nd
        (nd (lf 0x1e21b3ea7a062435ce2142ecb8276944c2) (lf 0x420a1735027084821802c38472))
        (nd (lf 0x2de50a3401e4a14680089428d0002c38856) (lf 0x28e50a3402306252ec091cc4d6bff2c1ca0)))
       (nd
        (nd (lf 0x7fe5823b667c624398c634a4df0dbb9c555) (lf 0x7fe38b29c064a150dc091cc51a807cbc5ed))
        (nd (lf 0x473739b9a862e7155403e5e291070b9c555) (lf 0x3ff2c1103)))
    let t7 : NatTree :=
      nd
       (nd
        (nd (lf 0x33a420abe0d4a1714c020a2a508010c1d77) (lf 0x2e2130783c4e514bd11942e29807cbc44e))
        (nd (lf 0x3c072939000ef2154c0161c2628010c1463) (lf 0x39b73ac867fee747e803e5e2cd0010c1c2b)))
       (nd
        (nd (lf 0x306e72904460c4842003bc9620) (lf 0x4ed28a3c4dc626660701ca5238d208511c))
        (nd (lf 0x1c07293606d862666001de4a49804145516) (lf 0x7fe5844648dc21447057942e8b807cbc823)))
    let t8 : NatTree :=
      nd
       (nd
        (nd (lf 0x1d872901009da52324db0c48d70010c21fe) (lf 0x8cae75730f95ceae6138394967))
        (nd (lf 0x624e2d102769459a) (lf 0xf8a161d81a942f1200414508d)))
       (nd
        (nd (lf 0x1b7739422242a7625c43942e2816418a106) (lf 0x426728bbe204a142180810823900c49d0f1))
        (nd (lf 0xffcb085d43f5ceb1b838210856) (lf 0x312748f4020a2ebb002c3840d)))
    let t9 : NatTree :=
      nd
       (nd
        (nd (lf 0x8a2e748ec0624e8f5002c388ea) (lf 0x7fe5839b8862e75078385cea0f007cbc855))
        (nd (lf 0x39b73a4767f8a172506ddcea0f092285c94) (lf 0xffd6246bd16dcea0f007cbc526)))
       (nd
        (nd (lf 0x7fe5830c6446e7152c03e5e4d8007cbc8fb) (lf 0x828b29c8b6e7404407886af60010c2809))
        (nd (lf 0x9c1ca443807cbca47) (lf 0x4d1082628102108c7)))
    let t10 : NatTree :=
      nd
       (nd
        (nd (lf 0x7feb13332ffd62574c0161c2398010c1941) (lf 0x578a1568c385ce8e30276949f3))
        (nd (lf 0x1a250ab4622c8413d807886ae99e6085426) (lf 0x1ca50a07c306e7261804042a13007cbc5df)))
       (nd
        (nd (lf 0x2042142e01ae71028020a2c6c803bc91ea) (lf 0x7fe5844026a2e715d07c5cea82070b9c574))
        (nd (lf 0x3f7738ae852aa754a0701ca2bd086189032) (lf 0x28e50a07c00ef2163460dce2ba04728503e)))
    let t11 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe5850124dc6244ac0a9428088010c1080) (lf 0x1ff8e2c3a033210896))
        (nd (lf 0x77923083aae752c4260c4e2000f10d18a) (lf 0x1f2f13fd111082ec002c389f6)))
       (nd
        (nd (lf 0x3408413b8d11082ac0f8b9d93b) (lf 0x2473098401f2f2894940428e90010c11db))
        (nd (lf 0x459082ac0532104a3) (lf 0x91cc307003bc923d)))
    let t12 : NatTree :=
      nd
       (nd
        (nd (lf 0x42442114a0cc8411840624e824802c3852a) (lf 0xaeb9c4d0))
        (nd (lf 0x39b7389a0380e5208c13b4a4af018394823) (lf 0x3ff7389a0380e5190023108230804145451)))
       (nd
        (nd (lf 0x308728c9e534e52324429ca227048b9cc89) (lf 0x44c42442808108238007cbc4c2))
        (nd (lf 0x35d2d10803bc845d) (lf 0x1563121b8380e5232408108452807cbc60e)))
    let t13 : NatTree :=
      nd
       (nd
        (nd (lf 0x3e5e51b0010c1d01) (lf 0x624e2780010c1009))
        (nd (lf 0x521ca24f8e92104b4) (lf 0xffcb05078670c4ebb002c3857d)))
       (nd
        (nd (lf 0x1069ca2f68102108a7) (lf 0x2044209ec09da517700f24ea38807cbca27))
        (nd (lf 0x1a9210809) (lf 0x3ff2c1d97)))
    let t14 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe38a054010516384b55ce2a280f10d900) (lf 0xf9792d25a0a181e87cdce282901285108))
        (nd (lf 0x1c42140c03127117401de4a388010c102b) (lf 0x7feb13200194a181e8171428841de085607)))
       (nd
        (nd (lf 0xb91ca24414d2108c9) (lf 0x35f73939e7dee7273c19908464803bc84f0))
        (nd (lf 0x7feb13078072e7319c020a2c5c8010c141e) (lf 0x1893a92601f2f2198245cec478010c10d1)))
    let t15 : NatTree :=
      nd
       (nd
        (nd (lf 0x37050b9ee7eee737c017142ecf003bc9049) (lf 0xffc715458aad4ecb0002c388a8))
        (nd (lf 0x218203e356e75538d7dce6f8010210492) (lf 0x7dee737c0b81082c1004145482)))
       (nd
        (nd (lf 0x779088c36ee7262c60dce61196ab9d52e) (lf 0x795cea97033210538))
        (nd (lf 0x28210a238ffcb074050c5ce4c5803bc912e) (lf 0xffcb08559ff960804827694a35)))
    let t16 : NatTree :=
      nd
       (nd
        (nd (lf 0x3aae7639c539ca21208239486f) (lf 0x5870b30424624358020a2ab1803bc857e))
        (nd (lf 0x58ca1767403e5e3200fe39489e) (lf 0x28e50a206ffd6244b060dce2a58990850bf)))
       (nd
        (nd (lf 0x7042086c03c4341e803e5e4dc09510948c) (lf 0x7fe583856ffc714358db9ca2fbbff2c207a))
        (nd (lf 0x6a50ba023408416080c1ca20a011285103) (lf 0xf250a206ffd6241e80161c27f8f9b9d511)))
    let t17 : NatTree :=
      nd
       (nd
        (nd (lf 0xe718907a) (lf 0x35573a268ffcb051ec1c8c483d007cbc581))
        (nd (lf 0x14a3131b203127163403e5e21a802c385f8) (lf 0x3c22123ce3c48414bc03e5e30c002c38890)))
       (nd
        (nd (lf 0x70b9c626) (lf 0x3ef738c00ffcb07678fe108ef1004145510))
        (nd (lf 0x8b6e7189803e5e3048041458f4) (lf 0x7eee71800759ca471003bc918c)))
    let t18 : NatTree :=
      nd
       (nd
        (nd (lf 0xf9790a47eee72544af942804807cbc457) (lf 0x473738ae84e0e514bc0161c289802c38967))
        (nd (lf 0xfd73a9720d4a171e8fddce6c40010c1d9e) (lf 0xe173934803c436574035d287a94aa9d0eb)))
       (nd
        (nd (lf 0x7feb1329c1e4a188c80161c5068010c147b) (lf 0x43173a0227e08412acc21ca506070b9d011))
        (nd (lf 0x3aa50a01236ee740440c10820a00c49c57e) (lf 0x1f87291f6052e730b51a908255802c388c1)))
    let t19 : NatTree :=
      nd
       (nd
        (nd (lf 0x308729436194a1440c13b4a4d6804109c07) (lf 0x21822063a0a1402443942a3d82e285e19))
        (nd (lf 0x15631329c038841434020a2a24002c389ba) (lf 0x2b050a2060546250780624e8c61e36949ad)))
       (nd
        (nd (lf 0x29773a232446e7254460dce4a8a04286157) (lf 0x348420b2a52ee725443f5ce8411b9b9d119))
        (nd (lf 0x336420b2a6dce52830aad4e875870b9d064) (lf 0x34773a89058ae74464a7884a728aa394942)))
    let t20 : NatTree :=
      nd
       (nd
        (nd (lf 0x1e272910e398842024689428cb810210937) (lf 0x218420c754a1778c249ca44388b210425))
        (nd (lf 0x5748415c47cdce86b8e03949ca) (lf 0x1b773a1ae0eaa7612803e5e23b802c38585)))
       (nd
        (nd (lf 0x4444213ec5c88422f8499430830041450d7) (lf 0x24730b0201ae750543c9430830010c1cfa))
        (nd (lf 0x3bc91ce) (lf 0x7feb131720eca140a80d908212bff2c1c94)))
    let t21 : NatTree :=
      nd
       (nd
        (nd (lf 0x828b33003c4343a003e5e2558010c1448) (lf 0x7231317201f2f1655ff960f12162b9d863))
        (nd (lf 0x28210a9e83c2e742ddffac4a41002c389bc) (lf 0x1cdb9da3e)))
       (nd
        (nd (lf 0x940429268ac285114) (lf 0x1a410a9e82088414783f5ce89c807cbc808))
        (nd (lf 0x183738c8c0043042f472942e6f3ff2c1086) (lf 0x66420a3c048e612980161c42a803bc9605)))
    let t22 : NatTree :=
      nd
       (nd
        (nd (lf 0x1c420954ffcb073e8b15ce8a60cf109152) (lf 0x7fe5841e64d5274738701ca4d402e2860f3))
        (nd (lf 0x7fe583ae4ffcb0466cd1dce8a6007cbc967) (lf 0x7feb133e409da5192885142e87a1f2860f3)))
       (nd
        (nd (lf 0x3b650a17a380e5147813b4a2c08010c1e24) (lf 0x28e50a3d63f8e511a47d9082458123984c8))
        (nd (lf 0x29a728a3c00b0e10200e5cec37038210435) (lf 0xffcb04044f1b4a2c098e2850bd)))
    let t23 : NatTree :=
      nd
       (nd
        (nd (lf 0x8794285e8010c1d3a) (lf 0x1572850bd))
        (nd (lf 0xe62108a7) (lf 0x13650a17a0cc8428740624eb028041451ae)))
       (nd
        (nd (lf 0x218232e0043081e8020a2829802c3845b) (lf 0x35272901267c62656c7f942a7a031394809))
        (nd (lf 0x46a4211c00cc84164c035d2b0a0010c1c94) (lf 0x2e472917c398e5202400860843004145084)))
    let t24 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe5828e82a4a15078c71428cd804145032) (lf 0x44c50bae401f2f1220865ce86c055285c9b))
        (nd (lf 0x2d2421358504214024528c4a50807cbc9a8) (lf 0x1da7291c07a8a1726caf8428048dbb9c5fc)))
       (nd
        (nd (lf 0x1ff8e2a4a96d210581) (lf 0x18042086a004307741ff960ef08ec210477))
        (nd (lf 0x77c8424dcc634a2ca8010c19cc) (lf 0x1a250a05601f2f147803e5e2348010c1c64)))
    let t25 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe38b1c26b12755cc0624eab98010c10fc) (lf 0x1e27288ae124e5115c0161c2558010c1449))
        (nd (lf 0x7fe38a8904e0e5115c4c842a7c003bc9213) (lf 0x551ca286088b9d478)))
       (nd
        (nd (lf 0x7cbc809) (lf 0x1ff8e2c5c803bc916d))
        (nd (lf 0x828b8800312756ac008610a80010c1c20) (lf 0x5c8841220071082440010c18d3)))
    let t26 : NatTree :=
      nd
       (nd
        (nd (lf 0x161ce5e002c38436) (lf 0xe2105ed))
        (nd (lf 0x9173887065462618c558c4a8b002c38582) (lf 0x2904284e039189516)))
       (nd
        (nd (lf 0xca50a012052e7404008942804802c3860a) (lf 0x39b738c742bca1402400861079802c388be))
        (nd (lf 0x24730a4c680e526e08514280482e285009) (lf 0x2d050a0128c0a14024e61428049b4285009)))
    let t27 : NatTree :=
      nd
       (nd
        (nd (lf 0x7feb12a2c39084778802084803042394435) (lf 0x1893a2da01f2f26b42490822b8010c1d1d))
        (nd (lf 0x451738c7403c43545803e5e4378010c10da) (lf 0x2183b245906274c4851430a384c189d31)))
       (nd
        (nd (lf 0xf9789306546240a80624e9098010c1de1) (lf 0xf10d525))
        (nd (lf 0x828a256ffd625494035d2cb0002c3852f) (lf 0x6aae755ac7e8c4a61807cbc9ca)))
    let t28 : NatTree :=
      nd
       (nd
        (nd (lf 0x846a76884245ce42c802c38a1d) (lf 0x20a2cad8010c1c53))
        (nd (lf 0xffcb07741ff960e8d98d285c2b) (lf 0x276945d4)))
       (nd
        (nd (lf 0xac9084480332105f8) (lf 0x1893aa5a01051435801de42b60d20851db))
        (nd (lf 0x1d672895a11084708803e5e3250041454bb) (lf 0x44a50a9e83aae7338c03e5e471002c3862a)))
    let t29 : NatTree :=
      nd
       (nd
        (nd (lf 0x3e573a380508e5148803e5e20a002c38522) (lf 0x1c0728b421e4a187f803e5e2fb802c3886f))
        (nd (lf 0x15850a9e85b04244446ddce648169210580) (lf 0x40850a9e8ffc71618c789ca4b3802c3848b)))
       (nd
        (nd (lf 0x7fe582238ffc71414c13b4a30c0010c1de3) (lf 0x3be4209fe25ca163e4091cc4810010c11a0))
        (nd (lf 0x2197389ae84ce5237c03e5e44f002c389ac) (lf 0x20ed28b02048e61479ff9608428010c21c7)))
    let t30 : NatTree :=
      nd
       (nd
        (nd (lf 0x810a1476c761ca23b808085c17) (lf 0x2d82129ca0eca151200624e2b60010c1085))
        (nd (lf 0x1129428ed8f0b9c8ec) (lf 0x7fe58399601f2f286c008608e88010c111c)))
       (nd
        (nd (lf 0x7e8c4c1a06f21053f) (lf 0x528c4836004145d8e))
        (nd (lf 0x7608426e894042af8807cbca0c) (lf 0x7fe5838a601f2f2408da9084ca002c38937)))
    let t31 : NatTree :=
      nd
       (nd
        (nd (lf 0x2a850c2aeffcb046800a5ce207802c38469) (lf 0x3ff2c1de3))
        (nd (lf 0x7fe58438e51ca149301990850e006ba503d) (lf 0x21829e8840a1855cb55cecb30010c1d1b)))
       (nd
        (nd (lf 0x11294309b007cbc52f) (lf 0x40472944e072e751140d1ca212003bc952d))
        (nd (lf 0x3ff1c54ac) (lf 0x2a210aab20cc84283403e5e4e4210286136)))
    let t32 : NatTree :=
      nd
       (nd
        (nd (lf 0x6b12744f41990830500c49d13d) (lf 0x7fe58217a41da51838b9108204804145874))
        (nd (lf 0x3d24208122b0a1745450a4e89e807cbc4f2) (lf 0x1893a308580a173e803e5e41f8010c203a)))
       (nd
        (nd (lf 0x42a420bf600ef245fc72108e5e002c3895c) (lf 0x7feb1231460c8417ec7c5ce86500c49d12e))
        (nd (lf 0x7821203601ae954c001de4a70802c38578) (lf 0x2ba42104601f2f166000860e6f0010c1863)))
    let t33 : NatTree :=
      nd
       (nd
        (nd (lf 0xffcb053d0ea9431008041458e5) (lf 0x3f5ce887018210823))
        (nd (lf 0x1ffac4af6002c389be) (lf 0x1cc286201)))
       (nd
        (nd (lf 0xffd6242447cdcec728010c207e) (lf 0x3f773939e570a1518c6ddcec728010c1de6))
        (nd (lf 0x13072918811ca1518c60dce724007cbc49f) (lf 0xf9791524e0e518b072942a3183b285c2b)))
    let t34 : NatTree :=
      nd
       (nd
        (nd (lf 0xca50bc7e0388414cc020a2a91802c384b0) (lf 0x14173a13211c21518c03e5e2c28010c1ccb))
        (nd (lf 0x22b73930c031275385ff960e6f1103949b0) (lf 0x94042a31891189060)))
       (nd
        (nd (lf 0x42e50bc60610e52940aad4ea94007cbc62b) (lf 0x7792158048e622400161c3059c5285e30))
        (nd (lf 0x1f2f175003e5e47000f10d94e) (lf 0x3d450bc60638a178c07790821b002c385ed)))
    let t35 : NatTree :=
      nd
       (nd
        (nd (lf 0x779227a00b0e1668008608b9154285474) (lf 0xffcb081f80b884a1080e21096a))
        (nd (lf 0x7cbc5d8) (lf 0x1ffac4caea10285474)))
       (nd
        (nd (lf 0x7a4e5102453142e5003c109430) (lf 0xd74a3fe01f2f14c9ff8e2ca419b21059c))
        (nd (lf 0x736e748a4c1908508172394409) (lf 0x587107e144e522880161c46d8010c1d0f)))
    let t36 : NatTree :=
      nd
       (nd
        (nd (lf 0x34250c0f403c4353180624eadb0010c108a) (lf 0x22db9ce39))
        (nd (lf 0x7cbc43b) (lf 0x7feb1298c398e5229c0161c44b0010c1e19)))
       (nd
        (nd (lf 0x1e21b17201051618c0161c4528010c1e28) (lf 0x1c07290de3482151d00161c2ac002c38a22))
        (nd (lf 0x7fe38a0f45042151d06ddce71c85139446d) (lf 0x46e10a8e8048e61860008610ab8010c1cdc)))
    let t37 : NatTree :=
      nd
       (nd
        (nd (lf 0x22373a29801f2f26f803e5e2470010c1d3e) (lf 0x7fe583974ffc71437007886a41003bc948c))
        (nd (lf 0x2c38907) (lf 0x1195ce8d19f2b9d1a3)))
       (nd
        (nd (lf 0x6d0a181e801de42d1002c385c9) (lf 0x10c1c7a))
        (nd (lf 0x672e75384ac08488180c49d17f) (lf 0x3f5cea70802c389ad)))
    let t38 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe50aa16064a161600a5ce40d0010c144c) (lf 0x216420a26344a1570045142a3a10cb9d512))
        (nd (lf 0x5870a48054a15079ff9610ab8010c1068) (lf 0x1f1738992290e5235403e5e30d007cbc565)))
       (nd
        (nd (lf 0x7fe5838f4ffcb078640f24e4378010c1cba) (lf 0x3aa50baf250884148832942f17065285d79))
        (nd (lf 0x42842146809da52408795ce264962b9d448) (lf 0x17142ebc81cb9c427)))
    let t39 : NatTree :=
      nd
       (nd
        (nd (lf 0x14173a99c432e7652401de4adb10b21094a) (lf 0x1fae753381f14281700f10d1aa))
        (nd (lf 0x22373a890ffd6246a8488c4a4a8041461b7) (lf 0x2d050baee1fae7426403e5e327802c388c7)))
       (nd
        (nd (lf 0x7f6e74640189ca49b81239862b) (lf 0x2c38589))
        (nd (lf 0x1893a91801f2f217dff960e9f002c384f2) (lf 0x1928501f)))
    let t40 : NatTree :=
      nd
       (nd
        (nd (lf 0xffca14344801ca299002c3896a) (lf 0x3e5e46a8041461a5))
        (nd (lf 0xffcb07474d5dce2e1802c3841c) (lf 0x3f7739348530a171e8a994288f805210408)))
       (nd
        (nd (lf 0x306e72690385ce517803bc9047) (lf 0x4737393481fae755100161c5080010c18f9))
        (nd (lf 0x26e3130b01e4a142900894285222db9ca2f) (lf 0x80ca1429032942ec91472850a4)))
    let t41 : NatTree :=
      nd
       (nd
        (nd (lf 0x25010a07c2088413c80810841f9e2210a22) (lf 0x351739348400e525a469042b1188728607e))
        (nd (lf 0x26c420b123aae722b819908279007cbc4ad) (lf 0x1e1739a5211c2140f84b10822d8010c1108)))
       (nd
        (nd (lf 0x7cdce648027694565) (lf 0x828a92a8488411c0731082cc007cbc937))
        (nd (lf 0x1e173896c6a484166051908234802c38533) (lf 0x3bc909a)))
    let t42 : NatTree :=
      nd
       (nd
        (nd (lf 0xec1082c88823944f2) (lf 0x1c07289e4228a182e00f24e82381a39483f))
        (nd (lf 0x1de4210ac306e718e01c1082e48010c124c) (lf 0x1e173a9de79c842159ff960ec9002c385fb)))
       (nd
        (nd (lf 0x1f450a2103dc84241c01de4ab984e10946a) (lf 0x7feb133ea3c484259c731ca2cc0010c2136))
        (nd (lf 0x352728b3066c841760189ca2cc00414507a) (lf 0xfedceadc802c38409)))
    let t43 : NatTree :=
      nd
       (nd
        (nd (lf 0x578a1673050a4e84d002c38831) (lf 0x34250a2100cc841614020a286e0332109bc))
        (nd (lf 0x82210585) (lf 0x220420b0a00430447c03e5e2369c5285108)))
       (nd
        (nd (lf 0x5c50bba06a2e74464260c508316b285108) (lf 0x308728c120105152b0385ce88c98e285e1e))
        (nd (lf 0x1fa31211a394a18468091cc325012398595) (lf 0x2b850a07c228a1720413b4a448002c3896e)))
    let t44 : NatTree :=
      nd
       (nd
        (nd (lf 0x1d050d0122b0a1a024229ca42f807cbc424) (lf 0x7fe5839fa0b8a1a02403e5e239003bc94cf))
        (nd (lf 0x21842e036ee728f032943404802c3894a) (lf 0x54884149001de4ab30010c11d5)))
       (nd
        (nd (lf 0xb0e237ccd9084df007cbc8c4) (lf 0x35773abd07fee7583c03e5e3160010c1d72))
        (nd (lf 0x34842137c5c4215098a554ecb40010c2156) (lf 0x2ac10a2c253c4242bc0624e2cd00c49c890)))
    let t45 : NatTree :=
      nd
       (nd
        (nd (lf 0x10e50a09e7fee7687c091cc46e8010c14c0) (lf 0xffd62472d011ca30d19cb9d0ac))
        (nd (lf 0x2c650a33655ca1466c035d2875802c38a34) (lf 0x847290aa6dce5186820042a3a00f10d1cb)))
       (nd
        (nd (lf 0xffcb07350fddce6e68a149d5f9) (lf 0x2a44212b8306e73734385ce4f480c49c553))
        (nd (lf 0x3f0420af06a2e737348a1082bc070b9cdcd) (lf 0x71082bc003bc8583)))
    let t46 : NatTree :=
      nd
       (nd
        (nd (lf 0x22b7398467a8a17878245cea2e003bc95f9) (lf 0x7fe58426c5b48426b4409428de82769462b))
        (nd (lf 0x36e7288826aee74710430c4c3f8ac28614d) (lf 0x38a50bc3c538a1449c6ddcea8884539443b)))
       (nd
        (nd (lf 0xffcb04754189ca27f804145511) (lf 0x7231290428527533c0624eab3007cbc409))
        (nd (lf 0x46373a97201f2f2288035d2cb4002c389b0) (lf 0x228a14200385cea4c8010c1c9b)))
    let t47 : NatTree :=
      nd
       (nd
        (nd (lf 0x2a0420960ffca1650483b4a4d69b3b9d499) (lf 0))
        (nd (lf 0xb0e1654a554ed1089839448e) (lf 0xb55ce6d480c49c583)))
       (nd
        (nd (lf 0x1ff96088a012398565) (lf 0x7fe5820545c42147b813b4a2ec004145948))
        (nd (lf 0x25010a3dc1c2e717141990830581e49c446) (lf 0x7782147b8690428f7003bc8890)))
    let t48 : NatTree :=
      nd
       (nd
        (nd (lf 0xd74b09400b0e269c0161c23b8010c104f) (lf 0x587381cffcb077981e90841895921059a))
        (nd (lf 0x21e50b97481ce5110407886aeb8010c119b) (lf 0x77921e20e46243700e9ca2208010c1dde)))
       (nd
        (nd (lf 0x41210454) (lf 0x1c2e7633828142834004145060))
        (nd (lf 0x7fe58429affcb046f5ff9608841b3b9d8ce) (lf 0x1f142a26007cbc4a6)))
    let t49 : NatTree :=
      nd
       (nd
        (nd (lf 0x1ffac486e00f10d1af) (lf 0x87ca17864575ce868870b9ce39))
        (nd (lf 0x12842093004c84703803e5e2cf802c39c22) (lf 0xf97912052aa743d40710824c008086029)))
       (nd
        (nd (lf 0x29a420a3c05c42404c01de4259002c38424) (lf 0x46942e5d0123989f6))
        (nd (lf 0x1f2f2374035d2a94003bc905e) (lf 0x43046f480942e5d002c38808)))
    let t50 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe582890758a146f473108239007cbc50c) (lf 0x1e642396a3b8a1421447142842802c38a1c))
        (nd (lf 0x3bc8472d4795ce87980f10d999) (lf 0x7cbc475)))
       (nd
        (nd (lf 0x14e72907e788841854445ce826804146065) (lf 0xe1739b6a01ae9625c6904290b03321086f))
        (nd (lf 0x7fe58209e570a174f86ddce6da8893948a9) (lf 0x1e21b3e481ce52198c19084b10ce18a1a5)))
    let t51 : NatTree :=
      nd
       (nd
        (nd (lf 0x828abac398e511c84b94284500c49c4b2) (lf 0x1044210de11884225803e5e264002c39cb5))
        (nd (lf 0x1b7738c6200b0e13300161c2fa002c3853f) (lf 0x701ca20a0010c1d5a)))
       (nd
        (nd (lf 0xffcb07568091cc2ea0010c1e1e) (lf 0x5cca185d477142e6e079285e28))
        (nd (lf 0x1a942e6e02e286175) (lf 0xe650b9b8004308535081430ba95c286175)))
    let t52 : NatTree :=
      nd
       (nd
        (nd (lf 0x5871106250e512600710845f184394498) (lf 0x45173ac8651ca1518c83b4a4a00041450e6))
        (nd (lf 0xf9790f200ef216680161c4ca002c38457) (lf 0x5c50c38e610e517dc5190844f003bc91dd)))
       (nd
        (nd (lf 0x624e8598010c1c81) (lf 0x10973a09204c8420606ddce8fe8010c103e))
        (nd (lf 0x6ddce49e00e2108cd) (lf 0x2123132903e6e724f04a1084668010c211a)))
    let t53 : NatTree :=
      nd
       (nd
        (nd (lf 0x3d0312a2201ae951880161c2af802c384aa) (lf 0x91cc2ee04c189d8e))
        (nd (lf 0x6a50b8c800b0e27080c94301d007cbc433) (lf 0x6ddce282802c38943)))
       (nd
        (nd (lf 0x42353ac28140a15274035ce805bff2c10a4) (lf 0x9650b8c803c4355900086105c0010c15a3))
        (nd (lf 0x7feb12ac8ffcb07140a554eb0a04f21086b) (lf 0x41da514241d942c318010c1cd4)))
    let t54 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe58207c10021412c03e5e2df8010c1c50) (lf 0x242a751883f5ceaa7002c38435))
        (nd (lf 0x34a7293c801f2f1684081083023ff2c211a) (lf 0x7feb12b68048e628940161c2c08010c10a4)))
       (nd
        (nd (lf 0x297738a3036ee75848fddce28c1db285c9b) (lf 0x344a145c8575ceca080f10d83c))
        (nd (lf 0xb0e1390e6dceca0807cbc8df) (lf 0x578a145c850a4e8ee802c38444)))
    let t55 : NatTree :=
      nd
       (nd
        (nd (lf 0x2c250ba2e1e4a1732c24908443802c38921) (lf 0x29553a3fe24ca1732c03e5e4fb006b9c812))
        (nd (lf 0xca50ba2e6d484172508d4e8ff802c38488) (lf 0x610e523344a1ca4668520854d2)))
       (nd
        (nd (lf 0x2e210a3645582156591a084acc003bc90b3) (lf 0x680e5163cb15ce89a8010c1011))
        (nd (lf 0xf0884acc09a2108fe) (lf 0x45173b4920408413fc940428d9113109598)))
    let t56 : NatTree :=
      nd
       (nd (nd (lf 0x276949f6) (lf 0)) (nd (lf 0xfc10832284c18a1b7) (lf 0x27908222002c3850d)))
       (nd (nd (lf 0xf72104cc) (lf 0x41108464812398509)) (nd (lf 0x9b1084d99271090ed) (lf 0)))
    let t57 : NatTree :=
      nd
       (nd
        (nd (lf 0x3b5738b76736e769240161c4b10010c1e30) (lf 0xffcb073dc03e5e466802c38615))
        (nd (lf 0x7fe583a2a6bee716ec449ca23a802c38414) (lf 0x223739b10306e7362060dce2dd8010c1c2f)))
       (nd
        (nd (lf 0x3fca173f4091cc4a0007cbc8be) (lf 0x7feb121d0894a173f4cf108490802c3889e))
        (nd (lf 0x46050baf2544214480a5dce6c4210285cfd) (lf 0x1c2e7262c091cc4af00f10d053)))
    let t58 : NatTree :=
      nd
       (nd
        (nd (lf 0x34821581cfc10847000f10d5b4) (lf 0x764a17778e6142ef180f10d0dc))
        (nd (lf 0x86189451) (lf 0x36773a0c84e0e528d80161c22a0010c1d9d)))
       (nd
        (nd (lf 0x21839fa39c6252b04b942a600010c1cf7) (lf 0xe46252b0035d280c802c38591))
        (nd (lf 0x364420afa79c8417d094042b0380e210943) (lf 0x1f2f2940b8842aec8010c1d15)))
    let t59 : NatTree :=
      nd
       (nd
        (nd (lf 0x6c0a14754199082e0807cbc942) (lf 0x3c0728b3e4a0215938575cea85802c39de2))
        (nd (lf 0x20a2a0f1cdb9d50b) (lf 0xb0e1094c190829516ab9c97b)))
       (nd
        (nd (lf 0xb8a1855807886a56002c38498) (lf 0x44850c2ac7e084292c00860ebc804145858))
        (nd (lf 0x40650c2ac01f2f281801de48c3802c38a4b) (lf 0x7feb12958710a175c8b8842b03879286156)))
    let t60 : NatTree :=
      nd
       (nd
        (nd (lf 0x761084040566944a6) (lf 0x7fe5843fc730a1a024b8842904096210808))
        (nd (lf 0x5a0a1a0240161c2c9810210424) (lf 0x7982148203f5ceab78010c102e)))
       (nd
        (nd (lf 0x4dc62558c7f94287e002c388e0) (lf 0x754a1779807886896003bc95b1))
        (nd (lf 0x11450d012428a1a0240404280b0123985d8) (lf 0x736e758cc0161c47f0010c1d17)))
    let t61 : NatTree :=
      nd
       (nd
        (nd (lf 0x1ca50d01245084269cea9434049f82109a7) (lf 0x34a728b7e4e0e518682b34a46e80e2109a7))
        (nd (lf 0xc21ca30d08c1898f4) (lf 0x1f64211824246254404854e81e80c49d644)))
       (nd
        (nd (lf 0x1893a9d201f2f11040161c3020010c1127) (lf 0x6d0a17648b4142ec901cb9c842))
        (nd (lf 0xa554ecb001d394866) (lf 0x36e7290cc684a17648f40c4c728010c150b)))
    let t62 : NatTree :=
      nd
       (nd
        (nd (lf 0xc49d0ac) (lf 0x312741780624ead8807cbc509))
        (nd (lf 0x736e7434401de4a74802c38580) (lf 0x7fe38a0c0214e521e40161c466802c38818)))
       (nd
        (nd (lf 0x40850ba3a6888472d4aa142e8ea10285d1d) (lf 0x25010abb266c8427d8091cc4648e4211cb5))
        (nd (lf 0x218428e048e623ec20908441802c38809) (lf 0x15250a1b4194a174e801de4b22002c38571)))
    let t63 : NatTree :=
      nd
       (nd
        (nd (lf 0x3e5e4a0002c3851e) (lf 0x1ff960893802c3886b))
        (nd (lf 0x7feb12bae66c842708b55ce8a303f394433) (lf 0)))
       (nd
        (nd (lf 0xffcb0518c6adce88b00e2108df) (lf 0xdb9ca513838210994))
        (nd (lf 0x7fe583af275ca175683f5ce88b215210a10) (lf 0x33a421328610e5289c9c1ca5138276944c8)))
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

private def cosmoCert7Bad2 : Bucket4Set where
  depth := 6
  isEmpty := false
  entryBits := 20
  entryMask := 0xfffff
  c1 := 107651451
  c2 := 683134635
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd (nd (lf 0x39c22389ac38994384f2) (lf 0)) (nd (lf 0x3c96738855) (lf 0x4502a3c4c2)))
       (nd
        (nd (lf 0x458f43c44e) (lf 0x458e1410da3c8c93c457))
        (nd (lf 0x388ea3847238454) (lf 0x414493846938457)))
    let t1 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c9c83c9b03841438408) (lf 0x411083c52f388a7))
        (nd (lf 0x3c8a7) (lf 0x410853852f)))
       (nd (nd (lf 0x410113c887) (lf 0x411273c809)) (nd (lf 0x41cdc3c9423c4883c441) (lf 0x45495)))
    let t2 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c5983c57a38498) (lf 0x3c5a13893738477))
        (nd (lf 0x41c9b3c8fb3c47738598) (lf 0x4544841103)))
       (nd
        (nd (lf 0x3c866) (lf 0x3c86f389ba3852a3851e))
        (nd (lf 0x4119b3c9a83c50c38890) (lf 0x388a53888738409)))
    let t3 : NatTree :=
      nd
       (nd
        (nd (lf 0x454ac38856) (lf 0x454bb))
        (nd (lf 0x3c82338962384e4384b4) (lf 0x41d5a4102b3c5ed)))
       (nd
        (nd (lf 0x41d9741d79388cd38425) (lf 0x384ee411d1411d53c9ca))
        (nd (lf 0x41c64410bd3c8be39cb5) (lf 0x3c8cd38558)))
    let t4 : NatTree :=
      nd
       (nd
        (nd (lf 0x45084384b0) (lf 0x410093c5bf38967384c5))
        (nd (lf 0) (lf 0x388083c58541cd4385fb)))
       (nd
        (nd (lf 0x3853f) (lf 0x410a43c409389f6))
        (nd (lf 0x41d723c9e43c51e38436) (lf 0x41d9d41086388c9)))
    let t5 : NatTree :=
      nd
       (nd
        (nd (lf 0x450603889e) (lf 0x411a0388833886b))
        (nd (lf 0x45863389b0384f6) (lf 0x389b3384ff)))
       (nd
        (nd (lf 0x39de2389213848b3845b) (lf 0x428093ca063848838470))
        (nd (lf 0x41ca041c943859138585) (lf 0x3c8df388093859a38582)))
    let t6 : NatTree :=
      nd
       (nd
        (nd (lf 0x411eb388fe38444) (lf 0x4146338435))
        (nd (lf 0x3c41439cbc38a1038580) (lf 0x385893857d385713855f)))
       (nd
        (nd (lf 0x4141e3c5df) (lf 0x41e1e3c4984103e41e30))
        (nd (lf 0x4507a41cfa41c7a41c53) (lf 0x41cf73886f385f4)))
    let t7 : NatTree :=
      nd
       (nd
        (nd (lf 0x4111f3c47241cba385c9) (lf 0x38823385d8))
        (nd (lf 0x41dde3894a) (lf 0x4124c3ca473c8083c59f)))
       (nd
        (nd (lf 0x388c1) (lf 0x411bd3c5223c4f2388be))
        (nd (lf 0x4587438513) (lf 0x41c2b3c8793c64038522)))
    nd (nd (nd t0 t1) (nd t2 t3)) (nd (nd t4 t5) (nd t6 t7))

private def cosmoCert_7 : CosmoStepCert where
  p0 := cosmoCert7P0
  p1 := cosmoCert7P1
  bad2 := cosmoCert7Bad2

private theorem cosmoCert_7_init :
    cosmoCert_7.p0.contains (packCosmo0 0 0 0) = true := rfl

private theorem cosmoCert_7_p0_c0 :
    checkRange (cosmoCert_7.p0.checkBucket (checkP0Entry cosmoDFA_6 cosmoDFA_7 cosmoCert_7))
      512 6 0 = true := rfl
private theorem cosmoCert_7_p0_c1 :
    checkRange (cosmoCert_7.p0.checkBucket (checkP0Entry cosmoDFA_6 cosmoDFA_7 cosmoCert_7))
      512 6 64 = true := rfl
private theorem cosmoCert_7_p0_c2 :
    checkRange (cosmoCert_7.p0.checkBucket (checkP0Entry cosmoDFA_6 cosmoDFA_7 cosmoCert_7))
      512 6 128 = true := rfl
private theorem cosmoCert_7_p0_c3 :
    checkRange (cosmoCert_7.p0.checkBucket (checkP0Entry cosmoDFA_6 cosmoDFA_7 cosmoCert_7))
      512 6 192 = true := rfl
private theorem cosmoCert_7_p0_c4 :
    checkRange (cosmoCert_7.p0.checkBucket (checkP0Entry cosmoDFA_6 cosmoDFA_7 cosmoCert_7))
      512 6 256 = true := rfl
private theorem cosmoCert_7_p0_c5 :
    checkRange (cosmoCert_7.p0.checkBucket (checkP0Entry cosmoDFA_6 cosmoDFA_7 cosmoCert_7))
      512 6 320 = true := rfl
private theorem cosmoCert_7_p0_c6 :
    checkRange (cosmoCert_7.p0.checkBucket (checkP0Entry cosmoDFA_6 cosmoDFA_7 cosmoCert_7))
      512 6 384 = true := rfl
private theorem cosmoCert_7_p0_c7 :
    checkRange (cosmoCert_7.p0.checkBucket (checkP0Entry cosmoDFA_6 cosmoDFA_7 cosmoCert_7))
      512 6 448 = true := rfl
private theorem cosmoCert_7_p0 :
    cosmoCert_7.p0.checkAll (checkP0Entry cosmoDFA_6 cosmoDFA_7 cosmoCert_7) = true := by
  apply Bucket4Set.checkAll_of_checkRange
  have h_0_0 := checkRange_of_halves cosmoCert_7_p0_c0 cosmoCert_7_p0_c1
  have h_0_1 := checkRange_of_halves cosmoCert_7_p0_c2 cosmoCert_7_p0_c3
  have h_0_2 := checkRange_of_halves cosmoCert_7_p0_c4 cosmoCert_7_p0_c5
  have h_0_3 := checkRange_of_halves cosmoCert_7_p0_c6 cosmoCert_7_p0_c7
  have h_1_0 := checkRange_of_halves h_0_0 h_0_1
  have h_1_1 := checkRange_of_halves h_0_2 h_0_3
  exact checkRange_of_halves h_1_0 h_1_1

private theorem cosmoCert_7_p1_c0 :
    checkRange (cosmoCert_7.p1.checkBucket (checkP1Entry cosmoDFA_6 cosmoDFA_7 cosmoCert_7))
      512 6 0 = true := rfl
private theorem cosmoCert_7_p1_c1 :
    checkRange (cosmoCert_7.p1.checkBucket (checkP1Entry cosmoDFA_6 cosmoDFA_7 cosmoCert_7))
      512 6 64 = true := rfl
private theorem cosmoCert_7_p1_c2 :
    checkRange (cosmoCert_7.p1.checkBucket (checkP1Entry cosmoDFA_6 cosmoDFA_7 cosmoCert_7))
      512 6 128 = true := rfl
private theorem cosmoCert_7_p1_c3 :
    checkRange (cosmoCert_7.p1.checkBucket (checkP1Entry cosmoDFA_6 cosmoDFA_7 cosmoCert_7))
      512 6 192 = true := rfl
private theorem cosmoCert_7_p1_c4 :
    checkRange (cosmoCert_7.p1.checkBucket (checkP1Entry cosmoDFA_6 cosmoDFA_7 cosmoCert_7))
      512 6 256 = true := rfl
private theorem cosmoCert_7_p1_c5 :
    checkRange (cosmoCert_7.p1.checkBucket (checkP1Entry cosmoDFA_6 cosmoDFA_7 cosmoCert_7))
      512 6 320 = true := rfl
private theorem cosmoCert_7_p1_c6 :
    checkRange (cosmoCert_7.p1.checkBucket (checkP1Entry cosmoDFA_6 cosmoDFA_7 cosmoCert_7))
      512 6 384 = true := rfl
private theorem cosmoCert_7_p1_c7 :
    checkRange (cosmoCert_7.p1.checkBucket (checkP1Entry cosmoDFA_6 cosmoDFA_7 cosmoCert_7))
      512 6 448 = true := rfl
private theorem cosmoCert_7_p1 :
    cosmoCert_7.p1.checkAll (checkP1Entry cosmoDFA_6 cosmoDFA_7 cosmoCert_7) = true := by
  apply Bucket4Set.checkAll_of_checkRange
  have h_0_0 := checkRange_of_halves cosmoCert_7_p1_c0 cosmoCert_7_p1_c1
  have h_0_1 := checkRange_of_halves cosmoCert_7_p1_c2 cosmoCert_7_p1_c3
  have h_0_2 := checkRange_of_halves cosmoCert_7_p1_c4 cosmoCert_7_p1_c5
  have h_0_3 := checkRange_of_halves cosmoCert_7_p1_c6 cosmoCert_7_p1_c7
  have h_1_0 := checkRange_of_halves h_0_0 h_0_1
  have h_1_1 := checkRange_of_halves h_0_2 h_0_3
  exact checkRange_of_halves h_1_0 h_1_1

private theorem cosmoCert_7_p2 :
    cosmoCert_7.bad2.checkAll (checkP2Entry cosmoDFA_6 cosmoCert_7) = true := rfl

private theorem cosmoCert_7_check :
    cosmoCert_7.check cosmoDFA_6 cosmoDFA_7 = true :=
  CosmoStepCert.check_of_parts cosmoCert_7_init cosmoCert_7_p0
    cosmoCert_7_p1 cosmoCert_7_p2

/-- Day-7 inclusion step: every atomic factor of `audioactive u` for
`u ∈ cosmoDFA_6` (`u ∈ DayOne`) is accepted by `cosmoDFA_7`. -/
theorem cosmoStep_7_sound (u v : List Sym)
    (hu : cosmoDFA_6.acceptsNat (u.map fun a ↦ a.toFin.val) = true)
    (hu_day : u ∈ DayOne) (hv : IsAtomicFactor v (audioactive u)) :
    cosmoDFA_7.acceptsNat (v.map fun a ↦ a.toFin.val) = true :=
  CosmoStepCert.sound cosmoDFA_6 cosmoDFA_7 cosmoCert_7 cosmoCert_7_check
    rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    u v hu hu_day hv

end

end Papers.arxiv_2409_20341

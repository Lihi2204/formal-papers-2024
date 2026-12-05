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
# Cosmological Step Certificates (Day 8)

Kernel-verified `CosmoStepCert` inclusion proofs for Day 8
of Section 3.3 of `arXiv:2409.20341`.

## Main results

- `cosmoStep_8_sound`: atomic factors of `audioactive u` for `u ∈ D_7` lie in `D_8`.
-/

namespace Papers.arxiv_2409_20341

public section

private abbrev nd := NatTree.node
private abbrev lf := NatTree.leaf
private def cosmoCert8P0 : Bucket4Set where
  depth := 9
  isEmpty := false
  entryBits := 20
  entryMask := 0xfffff
  c1 := 225774575
  c2 := 441378017
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd (nd (lf 0x14994) (lf 0x491a51d19c1041a)) (nd (lf 0) (lf 0x38500184480d49509539)))
       (nd (nd (lf 0x4909b3848b1048f06808) (lf 0x38522109a0)) (nd (lf 0x3c55d1d413) (lf 0x61c7)))
    let t1 : NatTree :=
      nd
       (nd (nd (lf 0x3c8db3897f) (lf 0x1d17318a1a)) (nd (lf 0x42808410f43c8b805d6b) (lf 0x4184e)))
       (nd
        (nd (lf 0x3c9963856f10466) (lf 0x385b51d095105b909097))
        (nd (lf 0x1d583105dc09585) (lf 0x461753c820388c41d20b)))
    let t2 : NatTree :=
      nd
       (nd (nd (lf 0x4210f3c5741062505cd6) (lf 0x1d0bb05e29)) (nd (lf 0x4914341dba05184) (lf 0)))
       (nd (nd (lf 0) (lf 0x492153c92e1897f)) (nd (lf 0x41cdc1c803060a0) (lf 0x3c4361d61e)))
    let t3 : NatTree :=
      nd
       (nd
        (nd (lf 0x149970951905dba055bd) (lf 0x3c482149dd420a005e00))
        (nd (lf 0) (lf 0x3858f1c5400610f)))
       (nd
        (nd (lf 0x48862108e805cdc) (lf 0x4901941e291c950145cd))
        (nd (lf 0x3c5601082d104fb05216) (lf 0x104b50945e)))
    let t4 : NatTree :=
      nd
       (nd
        (nd (lf 0x1d9f51d52a1c862091fa) (lf 0x418b6))
        (nd (lf 0x41da4418d9090ca) (lf 0x145020d4ab)))
       (nd (nd (lf 0x1d11a09919) (lf 0xd0be09c91)) (nd (lf 0) (lf 0x3c5b91d93a1d46f05d12)))
    let t5 : NatTree :=
      nd
       (nd
        (nd (lf 0x41d1205da4058d9055a7) (lf 0x3c60538510))
        (nd (lf 0x459193c48f058b6) (lf 0x45c91091f4)))
       (nd (nd (lf 0x1c5c2148a3) (lf 0x4919c1cd79)) (nd (lf 0x1d8cb1cc03) (lf 0xd86f)))
    let t6 : NatTree :=
      nd
       (nd (nd (lf 0x41df33c8c5) (lf 0x485423c54d)) (nd (lf 0x3c5701cc291899b) (lf 0x1442110990)))
       (nd (nd (lf 0x3c4b538559188e010a28) (lf 0x389de)) (nd (lf 0x3c6241d4e1105c6) (lf 0x41070)))
    let t7 : NatTree :=
      nd
       (nd (nd (lf 0x4961e4915310944) (lf 0x108fe)) (nd (lf 0x10921104560d9bf) (lf 0x3840c05df3)))
       (nd (nd (lf 0xd107099a8) (lf 0)) (lf 0))
    let t8 : NatTree :=
      nd
       (nd
        (nd (lf 0x418653c99b388a61d054) (lf 0x149e5))
        (nd (lf 0x3c9783c4ad0d92509830) (lf 0x9a0f09079)))
       (nd (nd (lf 0x1096509443) (lf 0x3891b1443c)) (nd (lf 0x4118c2593a) (lf 0x1d4641d440)))
    let t9 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x10509)) (nd (lf 0x454434101c1d00814488) (lf 0x3c5d7)))
       (nd (nd (lf 0x3c8080518c) (lf 0)) (nd (lf 0x45830) (lf 0x496394916e45079388cf)))
    let t10 : NatTree :=
      nd
       (nd (nd (lf 0x1d10c) (lf 0x1d5e11d591)) (nd (lf 0x386091d41b1047405cbe) (lf 0x494c614416)))
       (nd (nd (lf 0x38880) (lf 0x3883a1d4b310598)) (nd (lf 0x4946414624) (lf 0x495951480300805)))
    let t11 : NatTree :=
      nd
       (nd (nd (lf 0x60f7) (lf 0x1d23611c1f105c1)) (nd (lf 0x3855405e2e) (lf 0x1d5450907c)))
       (nd (nd (lf 0x3c8c03c58e) (lf 0x1490a145d8)) (nd (lf 0x41cbe10506) (lf 0x3c5b11c606)))
    let t12 : NatTree :=
      nd
       (nd (nd (lf 0x3c4e6) (lf 0x491151486205c85)) (nd (lf 0) (lf 0x612d42234054653c509)))
       (nd
        (nd (lf 0x38977188bf14631091b3) (lf 0xd8c605543))
        (nd (lf 0x5d63) (lf 0x411e81d94509e12)))
    let t13 : NatTree :=
      nd
       (nd
        (nd (lf 0x45e123c98838a2c0d603) (lf 0x1d4c6149d2108dd10412))
        (nd (lf 0x4942c3853e18934) (lf 0x4154341039)))
       (nd (nd (lf 0x10620) (lf 0x41c850602c051e8)) (nd (lf 0x3c555) (lf 0x41465184fb104aa06026)))
    let t14 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x421763c5583892e)) (nd (lf 0x3c997) (lf 0x38997189ec145c505d1a)))
       (nd (nd (lf 0x38564) (lf 0x1d223149d50d18105df8)) (nd (lf 0x410c1105d1) (lf 0x4212d108bd)))
    let t15 : NatTree :=
      nd
       (nd
        (nd (lf 0x4915e421e61c5ca0519f) (lf 0))
        (nd (lf 0x3845d1c40e09c0706176) (lf 0x494b341df8148ce)))
       (nd
        (nd (lf 0x11d36050c1) (lf 0x505c1d6391d16e))
        (nd (lf 0x3c47414611) (lf 0x41d1a384d21056205dac)))
    let t16 : NatTree :=
      nd
       (nd
        (nd (lf 0x1d0d514448109b7) (lf 0x39c0d1c4530da0f))
        (nd (lf 0x189e5104c9) (lf 0x386181d5c31d0f80942c)))
       (nd
        (nd (lf 0x3882038517) (lf 0x1d50838a2810a2c05dab))
        (nd (lf 0x4206e41d3c1d1f905dce) (lf 0)))
    let t17 : NatTree :=
      nd
       (nd
        (nd (lf 0x454e7388fe) (lf 0x4605a41dce1047d))
        (nd (lf 0x3c9d0) (lf 0x41dab14a1a1454f090d1)))
       (nd (nd (lf 0x1d4991c6380606e05d3c) (lf 0x14494)) (nd (lf 0x38996) (lf 0x4119e)))
    let t18 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c93b) (lf 0x41d161c83d10890))
        (nd (lf 0x4206b3c9181d16a05103) (lf 0x41cf339ca21d01709019)))
       (nd (nd (lf 0) (lf 0x4915a18803)) (nd (lf 0x4621b3c83a) (lf 0x1045d)))
    let t19 : NatTree :=
      nd
       (nd (nd (lf 0x104ef0606b) (lf 0x5cf3)) (nd (lf 0x1099705d16) (lf 0x3c8a9)))
       (nd (nd (lf 0x1c5570a21b) (lf 0x1d1d9)) (nd (lf 0) (lf 0x485df1485b105cd)))
    let t20 : NatTree :=
      nd
       (nd (nd (lf 0x94ab05d4c) (lf 0x3c408)) (nd (lf 0x41cc2) (lf 0x109f0)))
       (nd (nd (lf 0x385b91ca351484b) (lf 0x4117a0953e)) (nd (lf 0x48638) (lf 0x3c97718631090be)))
    let t21 : NatTree :=
      nd
       (nd
        (nd (lf 0x450be3c53e1d58d) (lf 0x3848f10493))
        (nd (lf 0x189d214412) (lf 0x3c5611093b10609090e7)))
       (nd (nd (lf 0x41d4c) (lf 0x10880)) (nd (lf 0x4957d108a3) (lf 0x490f8389f2)))
    let t22 : NatTree :=
      nd
       (nd (nd (lf 0x145d71042105c6b) (lf 0x385701499b108a605dbe)) (nd (lf 0) (lf 0x3854d)))
       (nd (nd (lf 0) (lf 0x49223)) (nd (lf 0x41c71384b5148e006035) (lf 0x41cb7)))
    let t23 : NatTree :=
      nd
       (nd (nd (lf 0x917c) (lf 0x42035144a7099bf)) (nd (lf 0x41d9d050f000001) (lf 0x9006)))
       (nd (nd (lf 0x4102705c71) (lf 0x41dbe14a2d1093805cb7)) (nd (lf 0x3c9c009107) (lf 0)))
    let t24 : NatTree :=
      nd
       (nd
        (nd (lf 0x41caf004023893238467) (lf 0x41e3a3c5a21850209925))
        (nd (lf 0x450b91d614) (lf 0x411a33c8b11cd5b)))
       (nd
        (nd (lf 0x108e405dfc) (lf 0x5c1d))
        (nd (lf 0x388bd1058f05443) (lf 0x485e7454ec38a1018626)))
    let t25 : NatTree :=
      nd
       (nd (nd (lf 0x90b9) (lf 0x4849a414430d1f4051a3)) (nd (lf 0x41dfc) (lf 0x41c1d05caf)))
       (nd (nd (lf 0) (lf 0x4908445925094ec)) (nd (lf 0x38808) (lf 0x3c611)))
    let t26 : NatTree :=
      nd
       (nd (nd (lf 0x495bb10416) (lf 0x10569091e0)) (nd (lf 0) (lf 0x1d4ed050c8)))
       (nd (nd (lf 0x41c89385da10803) (lf 0x386201048b)) (nd (lf 0x104b0) (lf 0x492363c559095aa)))
    let t27 : NatTree :=
      nd
       (nd
        (nd (lf 0x455aa1d80c09171) (lf 0x384b01d9261449c10872))
        (nd (lf 0x3c42f1d47e) (lf 0x485521ccc7)))
       (nd
        (nd (lf 0x14558105b505137) (lf 0x49607))
        (nd (lf 0x4962a388c0) (lf 0x1cd821043f0d9a805c89)))
    let t28 : NatTree :=
      nd
       (nd
        (nd (lf 0x385091c4ba1493406222) (lf 0x1d607))
        (nd (lf 0x250171d62a05869) (lf 0x1d1a5109fb1086205d7a)))
       (nd (nd (lf 0x3c892) (lf 0x941e)) (nd (lf 0x384081da171049809d4b) (lf 0x105eb0a0c3098c6)))
    let t29 : NatTree :=
      nd
       (nd
        (nd (lf 0x460c3458c6109af10816) (lf 0x45d4b41d0d38965148c5))
        (nd (lf 0x494cd484d3148e809603) (lf 0x3ca373c56c384771d5bb)))
       (nd
        (nd (lf 0x42222144fb) (lf 0x3888738555))
        (nd (lf 0x418691c529185cd144d8) (lf 0x41d7a410c83c6273c48e)))
    let t30 : NatTree :=
      nd
       (nd
        (nd (lf 0x1c572149ec06141) (lf 0x3857b1d526))
        (nd (lf 0x1d87b0611e) (lf 0x454ff3c97f38558)))
       (nd
        (nd (lf 0x3c5d80d58505d31) (lf 0x3849d1d913411b61085f))
        (nd (lf 0x421473898b1c60a145b9) (lf 0x145ff109d5091810508c)))
    let t31 : NatTree :=
      nd
       (nd
        (nd (lf 0x4108c3c4683884d25508) (lf 0x10a21094ff))
        (nd (lf 0x41d31384e91c5261c51d) (lf 0x1d00f1448f091aa09011)))
       (nd
        (nd (lf 0x421413c9ee3c85510989) (lf 0x3847405cc2))
        (nd (lf 0x4211e1c4480d539051b6) (lf 0x41d63384511d595)))
    let t32 : NatTree :=
      nd
       (nd
        (nd (lf 0x420e341e333856914555) (lf 0x41d6b384161c560))
        (nd (lf 0x41e191d57d1848e090b4) (lf 0x458650519e)))
       (nd (nd (lf 0x18a371084d06230) (lf 0x38803)) (nd (lf 0x1c84f) (lf 0x4954a149881053e094e7)))
    let t33 : NatTree :=
      nd
       (nd (nd (lf 0x421c73c49c38872) (lf 0x144e609865)) (nd (lf 0x422303c9d214509) (lf 0x60e3)))
       (nd (nd (lf 0) (lf 0x1440810977)) (nd (lf 0x450b43843f094780584e) (lf 0)))
    let t34 : NatTree :=
      nd
       (nd (nd (lf 0x4100814474) (lf 0x104d2)) (nd (lf 0x458d71c96d) (lf 0x41e001d5ef05cf901c04)))
       (nd (nd (lf 0x1d4ee) (lf 0x1d2020906b)) (nd (lf 0x9d56) (lf 0x1d5111c9e23c5b505db4)))
    let t35 : NatTree :=
      nd
       (nd
        (nd (lf 0x1046341db4098d70940c) (lf 0x45d56388e411dad0d07c))
        (nd (lf 0x1d8b2) (lf 0x4506b1c43305008)))
       (nd (nd (lf 0x41cd6389e51447a109e9) (lf 0x185b51056405c15)) (nd (lf 0) (lf 0x41cf9)))
    let t36 : NatTree :=
      nd
       (nd
        (nd (lf 0x41c2e3893d095b8090ed) (lf 0x3c9ec25428145b1))
        (nd (lf 0x255e4) (lf 0x1d10e1c5df148c01458e)))
       (nd
        (nd (lf 0x3c8bf3885f1c81014626) (lf 0x49583259ae))
        (nd (lf 0x3c5ff389d50d8de) (lf 0x490951d1c914a2b10554)))
    let t37 : NatTree :=
      nd
       (nd (nd (lf 0x38a21) (lf 0x388ce1d215)) (nd (lf 0x1d09f) (lf 0x450ca1d05905c2e)))
       (nd (nd (lf 0x1083a0d5a6) (lf 0x4856038989)) (nd (lf 0x3c5d63893b1d15a0915c) (lf 0)))
    let t38 : NatTree :=
      nd
       (nd
        (nd (lf 0x414321d00a) (lf 0x411fd389af38816))
        (nd (lf 0x389d2250381d4b21050b) (lf 0x3c8e8185a214978144ad)))
       (nd
        (nd (lf 0x3844c1091b05e33) (lf 0x415ea3c4fb1d54a))
        (nd (lf 0x149ed0d199) (lf 0x41c2b3c4d8)))
    let t39 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x488031c46c09933))
        (nd (lf 0x385eb0d6080552f051fd) (lf 0x1d4431d1111c9141049c)))
       (nd
        (nd (lf 0x389fb38862259f718611) (lf 0x14808108ac05c2b050fc))
        (nd (lf 0x3c934108cf055ea) (lf 0x258811d8301d1cc)))
    let t40 : NatTree :=
      nd
       (nd (nd (lf 0x1489214560106040d9d4) (lf 0x38421)) (nd (lf 0x10448098bc) (lf 0xd1fa)))
       (nd
        (nd (lf 0x1d4cd1c4d31448205573) (lf 0x4105c))
        (nd (lf 0xd5a1) (lf 0x3c8e01d025094f209027)))
    let t41 : NatTree :=
      nd
       (nd
        (nd (lf 0x454f2450273c4a7) (lf 0x2558d1c5421891838463))
        (nd (lf 0x41573) (lf 0x9050050f4)))
       (nd
        (nd (lf 0x3ca2d38938) (lf 0x3897e1d12c1098205039))
        (nd (lf 0x144360961c09151458bc) (lf 0x1c441)))
    let t42 : NatTree :=
      nd
       (nd (nd (lf 0x3849318574) (lf 0x41e2e)) (nd (lf 0x10500) (lf 0x3c412061cf)))
       (nd
        (nd (lf 0x1d0ba) (lf 0x414461d53f0d96805c49))
        (nd (lf 0x4193010422) (lf 0x388a31d51c1d1ea1455d)))
    let t43 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x41db03c84b148db1097f)) (nd (lf 0x4202c) (lf 0x41c49148b8)))
       (nd
        (nd (lf 0x38604389f0) (lf 0x149961056f055bc05423))
        (nd (lf 0x251cc14820108c405446) (lf 0x4952a421cf38548)))
    let t44 : NatTree :=
      nd
       (nd
        (nd (lf 0x3847d1d4281d0f6) (lf 0x41c7f))
        (nd (lf 0x414a53ca1a3c54f) (lf 0x421271d5e4189c0)))
       (nd
        (nd (lf 0x484413c4941d9ae) (lf 0xa05a0906005104))
        (nd (lf 0x1c5521040c) (lf 0x3888d149861055f3c982)))
    let t45 : NatTree :=
      nd
       (nd
        (nd (lf 0x41da91c8d01454d054a5) (lf 0x1da1d1892e06127))
        (nd (lf 0x3843105c7f) (lf 0x45060411041d86114570)))
       (nd (nd (lf 0x49054109de) (lf 0x384c9144b510559)) (nd (lf 0x3c448389b7) (lf 0)))
    let t46 : NatTree :=
      nd
       (nd
        (nd (lf 0x41cf1385351c818) (lf 0x384ef))
        (nd (lf 0x45187250d5) (lf 0x4593e3c8ce1d03809837)))
       (nd
        (nd (lf 0x41dac1c9280d9c40d02e) (lf 0x41c591c5e70944a05ceb))
        (nd (lf 0x3c85b385cd) (lf 0x6193)))
    let t47 : NatTree :=
      nd
       (nd (nd (lf 0x42193146051051009187) (lf 0x1ce0d0993e)) (nd (lf 0x1c49a) (lf 0x4544a05cf1)))
       (nd (nd (lf 0x6147) (lf 0x1d9f7185d6)) (nd (lf 0x1d8811d0840612405c59) (lf 0x38890090cc)))
    let t48 : NatTree :=
      nd
       (nd
        (nd (lf 0x9495) (lf 0x146271448e))
        (nd (lf 0x3c421389901088710555) (lf 0x3850b185600a180)))
       (nd
        (nd (lf 0x421241d54e1d0830501c) (lf 0xd4f2))
        (nd (lf 0x1c42414a371456c10477) (lf 0x3c9ed385c610431)))
    let t49 : NatTree :=
      nd
       (nd
        (nd (lf 0x1d46a05d0d05045) (lf 0x491e3389441d0f2))
        (nd (lf 0x3849c251661d1151092e) (lf 0x38921384561d59a05865)))
       (nd (nd (lf 0x45495388ac1d52505432) (lf 0)) (nd (lf 0x1cd05149821088d) (lf 0x4618010408)))
    let t50 : NatTree :=
      nd
       (nd (nd (lf 0x5458) (lf 0x495f6420d410451)) (nd (lf 0) (lf 0x149ee1485505149)))
       (nd (nd (lf 0x9608) (lf 0x3c8a31855d14468)) (nd (lf 0) (lf 0x41ca11d15e1c62f104e9)))
    let t51 : NatTree :=
      nd
       (nd (nd (lf 0x1057b) (lf 0x3c6261c4e210535)) (nd (lf 0x1497f1055809501060d4) (lf 0)))
       (nd
        (nd (lf 0x414583c502148c41049d) (lf 0x5e3a05ca1))
        (nd (lf 0x411031456f) (lf 0x41149145b51098b)))
    let t52 : NatTree :=
      nd
       (nd (nd (lf 0x108c0) (lf 0x421cb1c4f510548)) (nd (lf 0x1d8441d047) (lf 0x5930)))
       (nd
        (nd (lf 0x5cfa054fd0140800c0b) (lf 0x384661d0df18986098de))
        (nd (lf 0x4586f) (lf 0x385dc1442f)))
    let t53 : NatTree :=
      nd
       (nd (nd (lf 0x389a01d14e) (lf 0x491f906234)) (nd (lf 0x41cfa414fd1d5f6061cb) (lf 0)))
       (nd
        (nd (lf 0x986f) (lf 0x484531c587105da))
        (nd (lf 0x3c99414559095a6) (lf 0x495c33841a1c896)))
    let t54 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c9dd39dad388e8145a2) (lf 0x410f010932104670d837))
        (nd (lf 0x41ddb148b1054d7) (lf 0x1c58a)))
       (nd
        (nd (lf 0x3c5cd1d483) (lf 0x389e91052209199050a4))
        (nd (lf 0x485571d03410a100d44a) (lf 0x3882d384fb094a805d49)))
    let t55 : NatTree :=
      nd
       (nd
        (nd (lf 0x454a841d491d06d05ddb) (lf 0x1d027))
        (nd (lf 0x3c8c41d1e31d04a) (lf 0x1860505dfe)))
       (nd (nd (lf 0x41c6b1097e) (lf 0xd0cc)) (nd (lf 0x3862505cda) (lf 0x10808)))
    let t56 : NatTree :=
      nd
       (nd
        (nd (lf 0x410730620c) (lf 0x4591f1d019))
        (nd (lf 0x485723c5c5099d40903e) (lf 0x25844109e50d5b805567)))
       (nd
        (nd (lf 0x420f73c9d50944e05027) (lf 0x254571d0d4095a10517a))
        (nd (lf 0x41dd31c5c8148a90599a) (lf 0x415bc385d1)))
    let t57 : NatTree :=
      nd
       (nd
        (nd (lf 0x1d60e1d143) (lf 0x4199a1493b))
        (nd (lf 0x1d4521c5f111ca20991f) (lf 0x1d1661c49e1491805073)))
       (nd
        (nd (lf 0x4220c1ca010d15c05dd3) (lf 0x4844839d361d45705e19))
        (nd (lf 0x5da9385621d04205db0) (lf 0x1483a)))
    let t58 : NatTree :=
      nd
       (nd
        (nd (lf 0x388dd3841211c0d0612b) (lf 0x410e51c409184ad))
        (nd (lf 0x1d8651457410618) (lf 0x1d0ae0561f05486)))
       (nd
        (nd (lf 0x61e6) (lf 0x4852910517))
        (nd (lf 0x4102a384aa1d9201c9b2) (lf 0xd5010996805076)))
    let t59 : NatTree :=
      nd
       (nd (nd (lf 0x41076) (lf 0x3c631)) (nd (lf 0x3c9863855f0d933050e5) (lf 0x41dfe149d00d17c)))
       (nd
        (nd (lf 0x4212b0502a) (lf 0x41cda1082005070))
        (nd (lf 0x1d42c) (lf 0x414863c8621cc7510996)))
    let t60 : NatTree :=
      nd
       (nd (nd (lf 0x1c546149c0) (lf 0x1d82c05d9d)) (nd (lf 0x1c52301003) (lf 0x3c488)))
       (nd (nd (lf 0x38982) (lf 0x490423ca2b1d0ea)) (nd (lf 0x148bf0d06b) (lf 0x1d153)))
    let t61 : NatTree :=
      nd
       (nd (nd (lf 0x3c43c10570) (lf 0)) (nd (lf 0x1054d) (lf 0x1c4b41492e109d2)))
       (nd (nd (lf 0x5014) (lf 0x38498384481c5921044c)) (nd (lf 0) (lf 0x3c9e53c47a)))
    let t62 : NatTree :=
      nd
       (nd
        (nd (lf 0x39c1f385c1051d3) (lf 0x4947e1d4191093d))
        (nd (lf 0x184e609c3b05cdf) (lf 0x3c56f05e32)))
       (nd (nd (lf 0x4548a3c90a) (lf 0x41ceb)) (nd (lf 0x14977099c40902e) (lf 0x38506)))
    let t63 : NatTree :=
      nd
       (nd (nd (lf 0x38598108ce09213) (lf 0x4502e1453e)) (nd (lf 0x3c80314561) (lf 0x384221d09b)))
       (nd
        (nd (lf 0x411d33c416) (lf 0x185550a175))
        (nd (lf 0x45c3b41cdf109f2) (lf 0x41e321c959145d60948a)))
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

private def cosmoCert8P1 : Bucket4Set where
  depth := 9
  isEmpty := false
  entryBits := 35
  entryMask := 0x7ffffffff
  c1 := 1178207433
  c2 := 334316971
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd
        (nd (lf 0x587130402d27426c8e10828000f2104b5) (lf 0x3484228c0161c2c78010c1cbe))
        (nd (lf 0x1ffac4cea1d010944e) (lf 0x371738c0c03843649405a4e90a807cbc4d8)))
       (nd
        (nd (lf 0xffcb073e4020a2c37803bc9143) (lf 0x3ff5895a6))
        (nd (lf 0xe642125c02d27114c17908497007cbc8db) (lf 0x7fe38b18c5dca181ac0c1ca210811398555)))
    let t1 : NatTree :=
      nd
       (nd
        (nd (lf 0x1a42127a7d6e728040e24e431007cbc58e) (lf 0x618a177f005a4ea16002c38564))
        (nd (lf 0x3ff2c1da4) (lf 0xdc5ce5008a4b9ca01)))
       (nd
        (nd (lf 0x246945b5) (lf 0x2494282e002c38a28))
        (nd (lf 0x2c450c0d60384361bc020a2c92803bc91f9) (lf 0x6c6e71818089cc48c00b49c560)))
    let t2 : NatTree :=
      nd
       (nd
        (nd (lf 0x34642132c58ee744b001de48a98010c1e3a) (lf 0x1a42131232ae7234000860ed23ff2c108c))
        (nd (lf 0x218383affcb072f863042804002c384c9) (lf 0x32650a31848ca174580a884a0f0010c2147)))
       (nd
        (nd (lf 0x2050a11802d2755f403e5e51b802c388ac) (lf 0x30553ab1a00b0e1550179082883ff589495))
        (nd (lf 0x5d04245448ad4eac6807cbc9ec) (lf 0x8e2128bc0a8a17358020a2a73802c38509)))
    let t3 : NatTree :=
      nd
       (nd
        (nd (lf 0xec3128940c4a171ac07086b04002c384e9) (lf 0x628c4a4a835189495))
        (nd (lf 0x12631289404884703403e5e4100010c1cf9) (lf 0xffcb0849c4a14309203518944a)))
       (nd
        (nd (lf 0x1f02122e272c627848070868170010c1573) (lf 0x588c4f0900b49c49a))
        (nd (lf 0xffc7161bcdd5cea3215e210535) (lf 0x2d573a2180e0841068179082e30010c2127)))
    let t4 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe38b0ca535a528dc070868fd016210412) (lf 0x5e42110002d2756540161c4620010c1d31))
        (nd (lf 0x6a3130de00ef242540161c22b0010c101c) (lf 0x8042110002d27552802084e038010c20d4)))
       (nd
        (nd (lf 0x649ca24a007cbc5d6) (lf 0x31250a3fa3586260c05190824e807cbc92e))
        (nd (lf 0x2c389e5) (lf 0x2ea50a2f40105141e41a10824e8010c1cf1)))
    let t5 : NatTree :=
      nd
       (nd
        (nd (lf 0x1ff960e359862861c7) (lf 0xf978b620043043042d142ed20010c1e32))
        (nd (lf 0x48d29380044e61574070868ae0010c11e8) (lf 0x2ee50bb485806243280d5ce21200f21047d)))
       (nd
        (nd (lf 0x2094281c803bc8557) (lf 0x30850bbe644ca140e43b94281c81ab9c83d))
        (nd (lf 0x9b042ad38041455aa) (lf 0x47d2754a86c14281c804145187)))
    let t6 : NatTree :=
      nd
       (nd
        (nd (lf 0xffcb08830169ca44900e10d968) (lf 0x5870ad26bae747a800860ea60010c14a5))
        (nd (lf 0x7fe583a627c6e747a8665ce86a0010c1c6b) (lf 0x2d84209a4535a51734020a2c8c807cbc631)))
       (nd
        (nd (lf 0x60ca1752404043013002c38466) (lf 0x7fe5839e2044e6140807086cd40010c1c2b))
        (nd (lf 0x51ce51714a2908e9b1172104fb) (lf 0x61908e9b0041460c3)))
    let t7 : NatTree :=
      nd
       (nd
        (nd (lf 0xef21548b5dce2a0116b9c4f5) (lf 0x1664209a46e2e713d4020a2ea58010c210f))
        (nd (lf 0x1ff9608c6006ba5508) (lf 0x89cc4cd8010c1cd6)))
       (nd
        (nd (lf 0xae942eda007285865) (lf 0x7fe50bb68728a188885f5ce4ac8b8b9d04a))
        (nd (lf 0x21421429015142eda002c389d5) (lf 0xf97901001f2f184401de4a598010c1dac)))
    let t8 : NatTree :=
      nd
       (nd
        (nd (lf 0x3843683c020a30ba804145027) (lf 0x7fe5839840c4a174680e24ea320010c1df3))
        (nd (lf 0x32450bb6045c8424b822142e8d3ff58906b) (lf 0x1693a2a601f2f1059ff8e2c928ccb9d82c)))
       (nd
        (nd (lf 0x2be420992ffcb078b8089cc2240010c1008) (lf 0x7feb133506bee7161ccb9082af80b49c5df))
        (nd (lf 0x1feb9c587) (lf 0x58712ca6f06264f892942e6d002c38558)))
    let t9 : NatTree :=
      nd
       (nd
        (nd (lf 0x2d142838004145c91) (lf 0xd850a0e0040a141c003e5e21b002c38890))
        (nd (lf 0x113285070) (lf 0xf250a0e001f2f2740008610500010c1149)))
       (nd
        (nd (lf 0x18a3120d60d46241ac03e5e2d10010c212b) (lf 0x23a50b9f41b0a172bc00860ee98010c1073))
        (nd (lf 0x31173ac281fca172bc04042a11806ba51cc) (lf 0x31ce523380161c48d8010c2176)))
    let t10 : NatTree :=
      nd
       (nd
        (nd (lf 0x48d293a47248428a03c94340401c49d042) (lf 0x378312b54064841088601ca2d880f21056f))
        (nd (lf 0x25c50d0100a8a1a0201514287a002c388c0) (lf 0x18850d010250a1a02001de4aca802c38a21)))
       (nd
        (nd (lf 0xc3211dad) (lf 0x6e48476b40161c4400010c1446))
        (nd (lf 0xffd625128ce1ca4ca002c38996) (lf 0xffcb0402003e5e4e0002c38a2c)))
    let t11 : NatTree :=
      nd
       (nd
        (nd (lf 0x58062635c8fa4e87c02f2105da) (lf 0x1ff8e285c807cbc90a))
        (nd (lf 0xbc84163c035ce8050010c1e2e) (lf 0x366420c4a4708424c805a4e8a1807cbc8bf)))
       (nd
        (nd (lf 0x1807289f60b4e5202007086c6f003bc919c) (lf 0x75ae74254d35ceaa70010c1cc2))
        (nd (lf 0x7fe5820e6044e62749ff960ee98010c1d0d) (lf 0x7fe58425645ce513ec37dce84a95f2108fe)))
    let t12 : NatTree :=
      nd
       (nd
        (nd (lf 0x1de490a802c384aa) (lf 0x6eae74108718c4a76011398934))
        (nd (lf 0xdf73ab22044e625fc035d2c22002c3884d) (lf 0x564e514f81d1ca42582d39453e)))
       (nd
        (nd (lf 0x161c25a8010c1ddb) (lf 0x7feb123e8388a172dc169ca2340246944fb))
        (nd (lf 0x23050a2061b0a1440c1a8c485f010285103) (lf 0x1b2109213)))
    let t13 : NatTree :=
      nd
       (nd
        (nd (lf 0x39d53abc8124a15218089cc27300b49c5e7) (lf 0))
        (nd (lf 0x7fe583a34648a177e0c3142efc15f21057b) (lf 0x22b53abc81b0a18798020a2a54003bc942c)))
       (nd
        (nd (lf 0x5f5ce271006ba593a) (lf 0x11c72891022d2752cc37dcea93002c385eb))
        (nd (lf 0x11573aa4c00b0e20b40161c21f8010c15ea) (lf 0x34ae71388645ce836839285869)))
    let t14 : NatTree :=
      nd
       (nd
        (nd (lf 0x2c8728b1c32ae73414020a2c18002c3897e) (lf 0x828c0b4044e62868035d281c0041458c6))
        (nd (lf 0x2ee50a0104dce518902d142e89007cbc605) (lf 0x2e3739a0a300e5265c361430e5807cbc56f)))
       (nd
        (nd (lf 0xbc1ca42d96439485b) (lf 0x3a242142073aa767dcc2142f198cab9c49e))
        (nd (lf 0x2e373893c456a767dc0d5cea20003bc957d) (lf 0x7fe583bb6694a178cc1b54ea1401b39485b)))
    let t15 : NatTree :=
      nd
       (nd
        (nd (lf 0x25c50a01046442425c215ce21982f210456) (lf 0x618a1402063142804002c389e9))
        (nd (lf 0x2010822b02f2109f0) (lf 0x78ca18888c914280400e10d8c6)))
       (nd
        (nd (lf 0x7d0a1402072142804002c38570) (lf 0x7fe58204e70c4245c41a108467811398803))
        (nd (lf 0x22050b33428c84233c07086ad08023945b9) (lf 0x33050a01044484105805a4e84a807cbc54f)))
    let t16 : NatTree :=
      nd
       (nd
        (nd (lf 0x37773abc2091a515d00161c24c0010c1cf3) (lf 0xffd6267107214308f0010c10f4))
        (nd (lf 0x7feb12b0affca153f4ee14311a007cbc5d8) (lf 0)))
       (nd
        (nd (lf 0x670e515b0271ca462007cbc502) (lf 0x3e421430420842860802c38604))
        (nd (lf 0x46c2154bc5a042860806b9d413) (lf 0x1cd73a17601f2f15340161c2dc813b9cc29)))
    let t17 : NatTree :=
      nd
       (nd
        (nd (lf 0xac9ca4040b1189d56) (lf 0x7feb1217c694a172143ed4e81c04d285c85))
        (nd (lf 0x4d084155403e5e4cd8010c206b) (lf 0x5e4210c401f2f20e801de4911802c388a6)))
       (nd
        (nd (lf 0x7fe5822085c8e5153c03e5e462803bc91e3) (lf 0x28c421270394842484401ca2eb80e10d501))
        (nd (lf 0x322e75264f11ca23a0010c2141) (lf 0x32d738b144dce528ac070868fa0010c1930)))
    let t18 : NatTree :=
      nd
       (nd
        (nd (lf 0x300e524b8dd5ce8ec8862108dd) (lf 0xd7dce901131b9c950))
        (nd (lf 0xffcb043d0070868cc802c38921) (lf 0xffcb073cc03e5e2ae803bc95f6)))
       (nd
        (nd (lf 0) (lf 0xf9792ee310a143044194283b06c2860e3))
        (nd (lf 0x22650a1821fca1838c0161c29f0010c1104) (lf 0x7f0a178cc7c0848688412850c1)))
    let t19 : NatTree :=
      nd
       (nd
        (nd (lf 0x828a9feffcb081ac020a2c8f8023949d5) (lf 0x1a221084d))
        (nd (lf 0x1917388d80bc84277806908247803bc8448) (lf 0x3fd73a40445ce524b815142eb5811398605)))
       (nd
        (nd (lf 0x7fe38a17c798a1774c8ad4ec9d007cbc8e0) (lf 0x45ae743d8215ce427803bc84d3))
        (nd (lf 0x7fe5841a8139a512382590845e969b9d0f6) (lf 0x31dce87b03c210872)))
    let t20 : NatTree :=
      nd
       (nd
        (nd (lf 0x161c2858010c11fd) (lf 0x69ae762c803e5e4f7003bc9115))
        (nd (lf 0xd9394509) (lf 0xae94306a003bc9583)))
       (nd
        (nd (lf 0x22050a3a600b0e76b4179084c580b49c552) (lf 0x1ffac4adc10449d19c))
        (nd (lf 0xb450bac6044e622fc03e5e48c006ba558d) (lf 0x215ce63a816394982)))
    let t21 : NatTree :=
      nd
       (nd
        (nd (lf 0x3f472945a01f2f218801de4b1c802c388ce) (lf 0x78ca140e4bc1ca516928b9d10e))
        (nd (lf 0xf44208ce51ce528b403e5e2aa802c385c1) (lf 0)))
       (nd
        (nd (lf 0xef24eb1500b49d47e) (lf 0x39d53a398728a178648224eb1508ab9d083))
        (nd (lf 0x22b53a3981b0a17738271ca2ff8113989c0) (lf 0x1007293da2d021467cf1942f0c803bc8803)))
    let t22 : NatTree :=
      nd
       (nd
        (nd (lf 0xbc1ca4ee84e39448e) (lf 0x650a176f80790841d0010c1ceb))
        (nd (lf 0x3ff58902e) (lf 0x51ce5277468dcea7083c21044c)))
       (nd
        (nd (lf 0xffd625820a6b4a4f280b49c638) (lf 0x1d3739ab62d02156f409108206007cbc8e8))
        (nd (lf 0x371739ab65cca1468dffac4a79062210522) (lf 0x53ca177f88b5ce6ad80e10d181)))
    let t23 : NatTree :=
      nd
       (nd
        (nd (lf 0x1b0a178a403e5e247802c384fb) (lf 0x9b9082a6804145443))
        (nd (lf 0xf884707c1a8c4a79002c384b0) (lf 0x1ff96111a002c38808)))
       (nd
        (nd (lf 0x1ac3120f20d46240b805a4e2a1002c385d1) (lf 0x12631205c044e61688035ce204804145060))
        (nd (lf 0x7c842a3287618902e) (lf 0x4c6e74020361431060041458bc)))
    let t24 : NatTree :=
      nd
       (nd
        (nd (lf 0x26e4212ee01f2f15840161c2e68010c10c8) (lf 0x149739c1a6e2e7383401de42a10010c18d9))
        (nd (lf 0x99884a06082210451) (lf 0x23221281869ae744680161c30c002c38421)))
       (nd
        (nd (lf 0x149739b0401051522800860c270010c119e) (lf 0xc7738a4c2fae73609ff960ade002c389fb))
        (nd (lf 0x5188426dc5f5ce293066285c2e) (lf 0x3b2e71498525ce293063b9cd82)))
    let t25 : NatTree :=
      nd
       (nd
        (nd (lf 0x2cad2930c0dc4250b005a4e224002c38990) (lf 0xd210493))
        (nd (lf 0x645cec658b5210997) (lf 0x5e420bd61d4841120035d2af2002c38522)))
       (nd
        (nd (lf 0x1f8085216) (lf 0x149738a8c044e628dc0161c28b802c3844c))
        (nd (lf 0x11e31291410ae75148471ca45c002c38562) (lf 0xffd6254e5000848d50113989ec)))
    let t26 : NatTree :=
      nd
       (nd
        (nd (lf 0xffcb0a020eedce84f816210559) (lf 0x24650c058240a1722407086c99807cbc4e6))
        (nd (lf 0x25f73a1d432ae7427c15143016002c3885f) (lf 0x8224e9118c42860f7)))
       (nd
        (nd (lf 0x1ff960ed603a39442f) (lf 0x7fe58236c01ae950a0525ce6ad802c38431))
        (nd (lf 0x7fe38b23e622e7482c421ca23d003bc954a) (lf 0x8224eadd8913948e8)))
    let t27 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x7fae7583803e5e454803bc909b))
        (nd (lf 0x601ca2b80113984ad) (lf 0xffcb0737cd7dceb070010c15bc)))
       (nd
        (nd (lf 0x37773b3ea3ac4246a803e5e313802c3849c) (lf 0x2fae753b4215ce81a007cbc97f))
        (nd (lf 0x8004254f8d35cec9302f2109f2) (lf 0x74484181003e5e49a002c389a0)))
    let t28 : NatTree :=
      nd
       (nd
        (nd (lf 0x1ff96101606c286230) (lf 0x11398611))
        (nd (lf 0xfc50b8fe5e0e5171400860e2c8010c10f0) (lf 0x19973a8325e0e5163836142ed600b49d61e)))
       (nd
        (nd (lf 0x28e729180ffcb07124020848030010c1d7a) (lf 0x1b650b942346e7644c3d942e50802c385b5))
        (nd (lf 0x803948c0) (lf 0x3ff5894ab)))
    let t29 : NatTree :=
      nd
       (nd
        (nd (lf 0x1234a313007cbc997) (lf 0x1f9ca42a807cbca2d))
        (nd (lf 0xd9084b0e011398631) (lf 0x7feb12b4251884141894942e3f803bc8862)))
       (nd
        (nd (lf 0x22650a8ca0bc8417700b94280e002c38620) (lf 0x9a1084bf841285465))
        (nd (lf 0x7fe5828b000b0e707c62142a328b118a180) (lf 0x1c21b06e01f2f17fc03e5e204002c38474)))
    let t30 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe5838b2ffcb043c003e5e4588010c102a) (lf 0x7feb1337e5d4a1550c03e5e2ac804145865))
        (nd (lf 0x3c5cea350010c212d) (lf 0x5a4eb1c80b49d054)))
       (nd
        (nd (lf 0x16810a8ca0bc8426bc089cc49700b49d4cd) (lf 0x1693900601ca1409c0161ce510010c1458))
        (nd (lf 0xf250b8e21d484200c20842a32802c384ef) (lf 0x7fe583af4ffc71510c1a8c4c92807cbc9d2)))
    let t31 : NatTree :=
      nd
       (nd
        (nd (lf 0x1ffac48fd0d939493b) (lf 0x68ce526582590824582f210944))
        (nd (lf 0x456a754208224eae18010c1c49) (lf 0x100728904091a515800161c49e8010c1cdf)))
       (nd
        (nd (lf 0xe58c510d8010c202c) (lf 0x19173912c2c462886c399ca2ac06fb9d0f2))
        (nd (lf 0x7bae743c805a4eac18010c11b6) (lf 0xc0394558)))
    let t32 : NatTree :=
      nd
       (nd
        (nd (lf 0x7feb121983ac42546437dce888807cbc558) (lf 0x2fae760301a10829a802c38463))
        (nd (lf 0x41ce51760830c485a0b21091b3) (lf 0x39e42111a6eae757bcd75ce8b980f21088d)))
       (nd
        (nd (lf 0x131b9c51d) (lf 0x7feb132662188412a803e5e4c3002c389f2))
        (nd (lf 0x26c10a42c4c6e735e41a10842680e10d0be) (lf 0xc7739af201f2f24ec03e5e2410010c1d49)))
    let t33 : NatTree :=
      nd
       (nd
        (nd (lf 0x20a285f003bc9042) (lf 0x23c10a26e1208410fc1c108416803bc952a))
        (nd (lf 0x1a650a3fa0fce510d8089cc2da8010c1da9) (lf 0x377738b9002d2715c8601ca4e8007cbc4ad)))
       (nd
        (nd (lf 0x3ff2c1039) (lf 0x20217054020a2a760010c2222))
        (nd (lf 0xe64210c43e42148580161c2ac8010c1db4) (lf 0x10c1865)))
    let t34 : NatTree :=
      nd
       (nd
        (nd (lf 0x6bae75668bc942ece8010c21c7) (lf 0x30c50c39e0daa7611003e5e4cb0010c14fd))
        (nd (lf 0) (lf 0x35d2cd7002c389b7)))
       (nd
        (nd (lf 0x61ee7450c981084bf002c38977) (lf 0xffcb07525ff960838002c38816))
        (nd (lf 0x12e50b9f203c8423a003e5e4600010c1039) (lf 0x3bc85df)))
    let t35 : NatTree :=
      nd
       (nd
        (nd (lf 0xffd62441c72142e758010c117a) (lf 0x371738be22d48415c040884828003bc8529))
        (nd (lf 0x3a442081035ce52428271ca45f9331090ed) (lf 0x7fe583c526cc8428b003e5e42a802c38408)))
       (nd
        (nd (lf 0xffcb076d0fa1430e3802c38493) (lf 0x7feb120f8ffcb08799ff960c32824694605))
        (nd (lf 0xffcb0888801de4229802c38448) (lf 0x23610a1f84148427a401de4a321982861c7)))
    let t36 : NatTree :=
      nd
       (nd
        (nd (lf 0x6e2e724a0525ce4940041458d7) (lf 0x5dae754448b5ce4940010c1dfc))
        (nd (lf 0x1d3739250ffcb0873c079084cb007cbc4b5) (lf 0x9cd2917effcb081b80161c4a2002c3848b)))
       (nd
        (nd (lf 0x68c8415bc6d0c4c3280e10d17c) (lf 0x60aa745981790851080d2108c0))
        (nd (lf 0x1a373a15c200842301ffac4b0186c285e00) (lf 0x39ae712e842842a6b8010c105c)))
    let t37 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe58424804ee7506c921082a4002c38803) (lf 0xffc715254d11082e096bb9c96d))
        (nd (lf 0x161c4d7802c388e4) (lf 0x1ff8e2a25006ba5457)))
       (nd
        (nd (lf 0) (lf 0x8ad4e8b30f7285104))
        (nd (lf 0x39142882007cbc560) (lf 0x75c841660ae942838007cbc8b8)))
    let t38 : NatTree :=
      nd
       (nd
        (nd (lf 0xc214287a05a285cf3) (lf 0x2c450a1e84c8a143d036142e799a339456f))
        (nd (lf 0x25ca173cc0690848d8010c2124) (lf 0x218286453ca143d06d94287a0d32850f4)))
       (nd
        (nd (lf 0x3637391a05c6e723400b942e0e80e10d06b) (lf 0x44e6173403e5e313007cbc42f))
        (nd (lf 0x1ffac48c0807cbc47a) (lf 0x3ff589968)))
    let t39 : NatTree :=
      nd
       (nd
        (nd (lf 0x75ae75318a31082cc0d921093b) (lf 0xee50c0dc091a516880161c4bf8010c108c))
        (nd (lf 0xb450c0d601f2f15c001de42f3802c385dc) (lf 0xcc142ed480414506b)))
       (nd
        (nd (lf 0x1ff942c98002c38506) (lf 0x7fe5822065dae76514399082ac02f210558))
        (nd (lf 0x24c50c28201f2f1714008610e78010c1d16) (lf 0x3717391a0588a1758c31dceca28010c206e)))
    let t40 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe38a9d874042478007908456003bc915e) (lf 0x12272896a01f2f2794020a2a25002c38598))
        (nd (lf 0x1c21b388010515254008610e58010c1d12) (lf 0x788e5228c981082aa002c3854d)))
       (nd
        (nd (lf 0x3e5e2b60010c1e33) (lf 0x3fd73b42e01f2f23100161c4e90010c1d9d))
        (nd (lf 0x1a57392282fae7245009dce807804145e12) (lf 0xd7dced0b816210982)))
    let t41 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe583bf0535a527b018942e2c802c3840c) (lf 0x947288425c8e525e0478c483000e10d495))
        (nd (lf 0x7ada528dc5f5ce85d00b49c529) (lf 0x11e3131781146270ec22142e2c80e10d44a)))
       (nd
        (nd (lf 0x29c50baf436862510dffac48be004145c3b) (lf 0x31ce5127003e5e2eb802c3883a))
        (nd (lf 0xb0e15201b54e80b80d2104e9) (lf 0x10c199a)))
    let t42 : NatTree :=
      nd
       (nd
        (nd (lf 0x3eb739c1a420a146d8645ce663bff2c21cb) (lf 0xe10d5a6))
        (nd (lf 0x58709a400430879800860efc0010c1486) (lf 0x2d27134c899428db013b9d830)))
       (nd
        (nd (lf 0x7086cea0010c1869) (lf 0x34d73a9061dca1712418942e6f806ba5166))
        (nd (lf 0x7fe583b3a38c6242e43a10844802f210564) (lf 0x780842748ae1084e900b49d1e3)))
    let t43 : NatTree :=
      nd
       (nd
        (nd (lf 0x10042091e01ca1510c8e94309683b085045) (lf 0x3e5e4ea8010c1cb7))
        (nd (lf 0x7fe583a2c73c84118c0790823180414593e) (lf 0x1c9428150010c1103)))
       (nd
        (nd (lf 0x1b050a8b0250a151601234a256806ba5881) (lf 0x4d821587c5f5ce51a802c38467))
        (nd (lf 0x3e421587c20942a2c037109019) (lf 0x3c650a8b044ca151606c142e6e077285458)))
    let t44 : NatTree :=
      nd
       (nd
        (nd (lf 0x94729074058e5104803e5e2848010c1070) (lf 0x7fe583c00618a1a020601ca209015109011))
        (nd (lf 0x2d143404074210466) (lf 0x7feb12a02ffcb0510cc91434040113984fb)))
       (nd
        (nd (lf 0x44ca156f0758848738010c1caf) (lf 0xd0942ade0c0394982))
        (nd (lf 0x21050ab78091a5184403e5e4c1002c38535) (lf 0x2fae718bc0161c4468010c1cfa)))
    let t45 : NatTree :=
      nd
       (nd
        (nd (lf 0xb0e24e0008610c98010c1cda) (lf 0x18ee726c815142e8b007cbc574))
        (nd (lf 0xc0394820) (lf 0xf979456058e520802d142edd00d2109d5)))
       (nd
        (nd (lf 0x7fe5838fe00ef215800161c2aa8010c1db0) (lf 0x10c1d1a))
        (nd (lf 0x14d694631) (lf 0x22b53a1aa3508411dc03e5e4f6802c38862)))
    let t46 : NatTree :=
      nd
       (nd
        (nd (lf 0x2fae727881234a497007cbc9dd) (lf 0x5aae754fc03e5e247002c388e8))
        (nd (lf 0x3ff2850c8) (lf 0x29ad28bac20ca163643c5ce82384518a05a)))
       (nd
        (nd (lf 0x1ff8e28358942850f0) (lf 0xd53948db))
        (nd (lf 0x1a04211c805ca161380161c46e8010c1c7f) (lf 0xffcb072bcd09428cf0e318991f)))
    let t47 : NatTree :=
      nd
       (nd
        (nd (lf 0xe1142e3580b49d236) (lf 0x2c388bd))
        (nd (lf 0x3ff589199) (lf 0x7fe584326ffcb0736806908462002c38872)))
       (nd
        (nd (lf 0x3a6e7409c05a4e88a8010c2808) (lf 0x6b4842794020a28650010c1e00))
        (nd (lf 0x2b84213ca36ae7409c6b9ca26c002c389de) (lf 0x7fe583b6000ef212680161c2478010c1443)))
    let t48 : NatTree :=
      nd
       (nd
        (nd (lf 0x440a157a81234a2240010c1dbe) (lf 0))
        (nd (lf 0x161394561) (lf 0x3c0420b6a5708416d4658c5061863b9c592)))
       (nd
        (nd (lf 0x7fe583ac6044e615d003e5e2e6804146180) (lf 0x1f2f125003e5e4518010c1dfe))
        (nd (lf 0x99142e6b01ab9d025) (lf 0x3ae42136e2044251e005a4e8af007cbc421)))
    let t49 : NatTree :=
      nd
       (nd
        (nd (lf 0xffd6260dc0161ce9b002c388cf) (lf 0x724841880af1084b28010c1e29))
        (nd (lf 0x7bca173580690823a002c38422) (lf 0xd5cec3080e10d4ab)))
       (nd
        (nd (lf 0x648a1776ca81ca2eb85a285ddb) (lf 0x3ff2c1dce))
        (nd (lf 0xffcb078643a9ca4018010c220c) (lf 0x7b4a1776c588c4ea5803bc95bb)))
    let t50 : NatTree :=
      nd
       (nd
        (nd (lf 0x1ff960e5b9bc189187) (lf 0x37dce8418c3211ca2))
        (nd (lf 0x735cea7700b49d4c6) (lf 0x7fe583b7c3948413bc05a4e8b7002c3849d)))
       (nd
        (nd (lf 0x7fe38a04e1c8a1463005a4e8fc802c3845d) (lf 0x10c1e19))
        (nd (lf 0x21821ca01051886c0161c304bff58915c) (lf 0x2a07293da23484221c03e5e21e0010c1dce)))
    let t51 : NatTree :=
      nd
       (nd
        (nd (lf 0x1b573a88632ae7510c0910840b01139848e) (lf 0x828a1724a2e7510c75884a9f0843948a9))
        (nd (lf 0x2c03129feffc7153c803e5e24e0010c1d63) (lf 0x20e7291807ada518c4eedcea218e9b9d443)))
       (nd
        (nd (lf 0x32a50bb565e0e5189dff8e2817002c38820) (lf 0x3f4728c4e01f2f1048525ce2e10113985d6))
        (nd (lf 0x622e7687407086cdf807cbc4a7) (lf 0x77921f051ce5189c05a4eb03802c3847d)))
    let t52 : NatTree :=
      nd
       (nd
        (nd (lf 0x779246c4dce525dc24942c5b063b9d511) (lf 0xffd6261bc93142e86802c3892e))
        (nd (lf 0x3bc93a446310a1730837dcea63042b9d87b) (lf 0x6842086204ee7103803e5e2da8010c1c85)))
       (nd
        (nd (lf 0x1234a4bf802c388a3) (lf 0x7fe5839ac4d82144dc1234a470041085008))
        (nd (lf 0x12084217c1234a49a003bc95c3) (lf 0x3b850bc5cffcb0838dff960860802c38500)))
    let t53 : NatTree :=
      nd
       (nd
        (nd (lf 0xe64209380bc84127003e5e23a003bc9054) (lf 0x151430c9bff2c1d6b))
        (nd (lf 0) (lf 0x7feb1324a57c8426803a9ca224007cbc978)))
       (nd
        (nd (lf 0x70b4a273002c3898b) (lf 0x48d2943422ae745383b0c4c378010c2234))
        (nd (lf 0x7250a88c748e5102003e5e449003bc94cd) (lf 0x24c6261bc37dce8a70010c211e)))
    let t54 : NatTree :=
      nd
       (nd
        (nd (lf 0x100729162058e51564089cc4f2803bc961e) (lf 0x300e51564525ce2c5017286035))
        (nd (lf 0x34a50bbe64d821559c8f042ab3862210517) (lf 0x779210800b0e23f80161c2880010c1d6b)))
       (nd
        (nd (lf 0x2b8421320168a1402015142804002c38989) (lf 0x17d738b94040a140207c842ad3803bc91a5))
        (nd (lf 0x24650a0106eee747240e24e2208010c1dab) (lf 0x3da50a01025ae712d005a4e2ab803bc915a)))
    let t55 : NatTree :=
      nd
       (nd
        (nd (lf 0x5870b8c00430838c008608c615c2105cd) (lf 0xf250c1400bc8418601234a40180f210421))
        (nd (lf 0x35a420b9a440a145240161c2bd802c38412) (lf 0x18ee7437c07086a9c802c3841a)))
       (nd
        (nd (lf 0xfb53b1020d084259415143095803bc9019) (lf 0x1d9739b041c8a141cc03e5e4c4002c39c0d))
        (nd (lf 0x218406a41862539c4b94309582f2109fb) (lf 0x618a185d8c1942ee992e286176)))
    let t56 : NatTree :=
      nd
       (nd
        (nd (lf 0xc4420c12168a1849c07086883807cbca1a) (lf 0x368420c1223484117436143093802c389f0))
        (nd (lf 0x7fe5844600384341f0839ca4f7097286127) (lf 0x5648414f888142ab98113988e0)))
       (nd
        (nd (lf 0x1cd73b240ffcb07284361428461f5b9c5f1) (lf 0x587082c0043074f000860e388010c11d3))
        (nd (lf 0x1bee752c815142e7c8010c1027) (lf 0x18a31318c292e717c4455cea590351898c6)))
    let t57 : NatTree :=
      nd
       (nd
        (nd (lf 0x30c50bc74300e521882388481f008085014) (lf 0xfa142f1d002c3893b))
        (nd (lf 0x69ae7416492108410002c38a10) (lf 0xb450c28e05ca150c80b10841000d210562)))
       (nd
        (nd (lf 0x1f2f233803e5e4018010c1cdc) (lf 0x1ff960a32bff2c11a3))
        (nd (lf 0x595a5157401de431c003bc8441) (lf 0xffd62631889942846006ba50d5)))
    let t58 : NatTree :=
      nd
       (nd
        (nd (lf 0x30553b35c36ae76194655cec32863b9c959) (lf 0x25173b0ca1bee745a81234a281136085184))
        (nd (lf 0x3c250b97c3b2e72564525ce4ac831285cbe) (lf 0x22b53b35c3a6e76194699428729ddb9d865)))
       (nd
        (nd (lf 0x21820ec044e6261807086ac280e10d0cc) (lf 0))
        (nd (lf 0x3586252a003e5e4ca006ba59f7) (lf 0x2ed73a1be35084229800860a328010c11a3)))
    let t59 : NatTree :=
      nd
       (nd
        (nd (lf 0x6390824e08039448f) (lf 0x6bee712d08d10824c0f9085184))
        (nd (lf 0x9dce40c0010c1ca1) (lf 0x5708415a4a39ca24790739448f)))
       (nd
        (nd (lf 0x1b2420a120348416e403e5e27d803bc8572) (lf 0x311738c14091a5266c020a2eab003bc962a))
        (nd (lf 0x1693abec00ef251f80161c2288010c2230) (lf 0)))
    let t60 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe5841ee1cce52188020a2a790010c18b6) (lf 0x45a4e842007cbc53e))
        (nd (lf 0xfc042b0f807cbc84b) (lf 0xffcb072240161c2af8010c1dba)))
       (nd
        (nd (lf 0x1b050c21e1bee754940161c23b802c38997) (lf 0x3672887802d274568035ce40810449d1a5))
        (nd (lf 0x97dcea8e007cbc468) (lf 0x7bae75494658c4e4880414502e)))
    let t61 : NatTree :=
      nd
       (nd
        (nd (lf 0x1ffac4d078b8b9d46f) (lf 0x25c50ba984148417446d0c4813807cbc448))
        (nd (lf 0x20c3132322c46285d407086a790010c1c2e) (lf 0x41942a5287da9d457)))
       (nd
        (nd (lf 0x564842020089cc313007cbc488) (lf 0x6a9ca253815109837))
        (nd (lf 0x3a6e7148c68108258039285c2b) (lf 0xe64209f61bee755141790827d80b49d019)))
    let t62 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe50c1a8650a174c470b4a48c003bc916e) (lf 0x1c21ab7001f2f189001de4a63002c38887))
        (nd (lf 0x371739a0affd62637807086b019a4b9c5c2) (lf 0x32450c39e584e526201514306a01839483a)))
       (nd
        (nd (lf 0x3e5e42d806ba5017) (lf 0x889ca20b002c3856f))
        (nd (lf 0x1a5739806324e523145f5ce601894285cf1) (lf 0x24e50ba7831c8423383990846702f2108ce)))
    let t63 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x9b9ca2a69132851e8)) (nd (lf 0x5e4a178c89b9ca20400d21050b) (lf 0)))
       (nd
        (nd (lf 0xef2581c0161c2ed0010c20f7) (lf 0x1234a2aa802c38932))
        (nd (lf 0x6c6e73414020a285a0010c1543) (lf 0x22730ac001f2f16e40161c3128010c1c89)))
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

private def cosmoCert8Bad2 : Bucket4Set where
  depth := 6
  isEmpty := false
  entryBits := 20
  entryMask := 0xfffff
  c1 := 234441301
  c2 := 400568393
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd (nd (lf 0x3c5b1) (lf 0x4506b41c2e)) (nd (lf 0x41c7f3c54f3896538598) (lf 0x41df338509)))
       (nd
        (nd (lf 0x41d1a4117a3c9dd3892e) (lf 0x454953c49c38997384d2))
        (nd (lf 0x458c641543388dd) (lf 0)))
    let t1 : NatTree :=
      nd
       (nd
        (nd (lf 0x410703c8c03c5d83c5c5) (lf 0x3c56f38559))
        (nd (lf 0x411043c4b5454e738977) (lf 0x3c9d0389213880338554)))
       (nd
        (nd (lf 0x3c8624118c3854d) (lf 0x4502741cd63c5b938996))
        (nd (lf 0x3c5093853538522) (lf 0x410e53ca2d3c58e41c85)))
    let t2 : NatTree :=
      nd
       (nd (nd (lf 0x3ca2b3c448) (lf 0x41dbe41dab389d2)) (nd (lf 0x41e323c9ed38820) (lf 0)))
       (nd
        (nd (lf 0x410f4389a0388ce) (lf 0x41d49414583c4163844c))
        (nd (lf 0x459193856f3849d38477) (lf 0x4107338506)))
    let t3 : NatTree :=
      nd
       (nd
        (nd (lf 0x41d7a39dad) (lf 0x458654108c))
        (nd (lf 0x41d3c3c54d385703843f) (lf 0x3c9963c8b1)))
       (nd
        (nd (lf 0x38408) (lf 0x3c56c3c5593c474))
        (nd (lf 0x41ca13c9773849c) (lf 0x411a33c8e83c8033853e)))
    let t4 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c48f41ddb3c5ff38517) (lf 0x3897e410083c570))
        (nd (lf 0x41d9d411fd388a6385d1) (lf 0x3c5583857b3845d)))
       (nd
        (nd (lf 0x3c53e3848f) (lf 0x3c8db3c5d73c4fb388fe))
        (nd (lf 0x41e3341cbe3c40838451) (lf 0x3c982388c038887)))
    let t5 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c62439ca238431) (lf 0x3c9883c8a33888d))
        (nd (lf 0x3c8ce39d36389e938609) (lf 0x41cb7410c138862)))
       (nd
        (nd (lf 0) (lf 0x3c80838412))
        (nd (lf 0x3c8203893b3854838463) (lf 0x410393c99439c1f389b7)))
    let t6 : NatTree :=
      nd
       (nd (nd (lf 0x3c4a7) (lf 0x3c9d538808)) (nd (lf 0x41c6b3c92e3c561) (lf 0x3c997)))
       (nd
        (nd (lf 0x41dfe41465) (lf 0x450b441c5938498))
        (nd (lf 0x41dd33c9783c8bf) (lf 0x41d313c627454433884d)))
    let t7 : NatTree :=
      nd
       (nd
        (nd (lf 0x388cf385c1384ef384c9) (lf 0x3c93b3893838558))
        (nd (lf 0x411e8411033c85b3c48e) (lf 0x411b63c8c43c41238448)))
       (nd
        (nd (lf 0x4119e3c9ee3855f38467) (lf 0x41c8938982385b5384aa))
        (nd (lf 0x41cda384fb38416) (lf 0x415bc3c482388723885f)))
    nd (nd (nd t0 t1) (nd t2 t3)) (nd (nd t4 t5) (nd t6 t7))

private def cosmoCert_8 : CosmoStepCert where
  p0 := cosmoCert8P0
  p1 := cosmoCert8P1
  bad2 := cosmoCert8Bad2

private theorem cosmoCert_8_init :
    cosmoCert_8.p0.contains (packCosmo0 0 0 0) = true := rfl

private theorem cosmoCert_8_p0_c0 :
    checkRange (cosmoCert_8.p0.checkBucket (checkP0Entry cosmoDFA_7 cosmoDFA_8 cosmoCert_8))
      512 6 0 = true := rfl
private theorem cosmoCert_8_p0_c1 :
    checkRange (cosmoCert_8.p0.checkBucket (checkP0Entry cosmoDFA_7 cosmoDFA_8 cosmoCert_8))
      512 6 64 = true := rfl
private theorem cosmoCert_8_p0_c2 :
    checkRange (cosmoCert_8.p0.checkBucket (checkP0Entry cosmoDFA_7 cosmoDFA_8 cosmoCert_8))
      512 6 128 = true := rfl
private theorem cosmoCert_8_p0_c3 :
    checkRange (cosmoCert_8.p0.checkBucket (checkP0Entry cosmoDFA_7 cosmoDFA_8 cosmoCert_8))
      512 6 192 = true := rfl
private theorem cosmoCert_8_p0_c4 :
    checkRange (cosmoCert_8.p0.checkBucket (checkP0Entry cosmoDFA_7 cosmoDFA_8 cosmoCert_8))
      512 6 256 = true := rfl
private theorem cosmoCert_8_p0_c5 :
    checkRange (cosmoCert_8.p0.checkBucket (checkP0Entry cosmoDFA_7 cosmoDFA_8 cosmoCert_8))
      512 6 320 = true := rfl
private theorem cosmoCert_8_p0_c6 :
    checkRange (cosmoCert_8.p0.checkBucket (checkP0Entry cosmoDFA_7 cosmoDFA_8 cosmoCert_8))
      512 6 384 = true := rfl
private theorem cosmoCert_8_p0_c7 :
    checkRange (cosmoCert_8.p0.checkBucket (checkP0Entry cosmoDFA_7 cosmoDFA_8 cosmoCert_8))
      512 6 448 = true := rfl
private theorem cosmoCert_8_p0 :
    cosmoCert_8.p0.checkAll (checkP0Entry cosmoDFA_7 cosmoDFA_8 cosmoCert_8) = true := by
  apply Bucket4Set.checkAll_of_checkRange
  have h_0_0 := checkRange_of_halves cosmoCert_8_p0_c0 cosmoCert_8_p0_c1
  have h_0_1 := checkRange_of_halves cosmoCert_8_p0_c2 cosmoCert_8_p0_c3
  have h_0_2 := checkRange_of_halves cosmoCert_8_p0_c4 cosmoCert_8_p0_c5
  have h_0_3 := checkRange_of_halves cosmoCert_8_p0_c6 cosmoCert_8_p0_c7
  have h_1_0 := checkRange_of_halves h_0_0 h_0_1
  have h_1_1 := checkRange_of_halves h_0_2 h_0_3
  exact checkRange_of_halves h_1_0 h_1_1

private theorem cosmoCert_8_p1_c0 :
    checkRange (cosmoCert_8.p1.checkBucket (checkP1Entry cosmoDFA_7 cosmoDFA_8 cosmoCert_8))
      512 6 0 = true := rfl
private theorem cosmoCert_8_p1_c1 :
    checkRange (cosmoCert_8.p1.checkBucket (checkP1Entry cosmoDFA_7 cosmoDFA_8 cosmoCert_8))
      512 6 64 = true := rfl
private theorem cosmoCert_8_p1_c2 :
    checkRange (cosmoCert_8.p1.checkBucket (checkP1Entry cosmoDFA_7 cosmoDFA_8 cosmoCert_8))
      512 6 128 = true := rfl
private theorem cosmoCert_8_p1_c3 :
    checkRange (cosmoCert_8.p1.checkBucket (checkP1Entry cosmoDFA_7 cosmoDFA_8 cosmoCert_8))
      512 6 192 = true := rfl
private theorem cosmoCert_8_p1_c4 :
    checkRange (cosmoCert_8.p1.checkBucket (checkP1Entry cosmoDFA_7 cosmoDFA_8 cosmoCert_8))
      512 6 256 = true := rfl
private theorem cosmoCert_8_p1_c5 :
    checkRange (cosmoCert_8.p1.checkBucket (checkP1Entry cosmoDFA_7 cosmoDFA_8 cosmoCert_8))
      512 6 320 = true := rfl
private theorem cosmoCert_8_p1_c6 :
    checkRange (cosmoCert_8.p1.checkBucket (checkP1Entry cosmoDFA_7 cosmoDFA_8 cosmoCert_8))
      512 6 384 = true := rfl
private theorem cosmoCert_8_p1_c7 :
    checkRange (cosmoCert_8.p1.checkBucket (checkP1Entry cosmoDFA_7 cosmoDFA_8 cosmoCert_8))
      512 6 448 = true := rfl
private theorem cosmoCert_8_p1 :
    cosmoCert_8.p1.checkAll (checkP1Entry cosmoDFA_7 cosmoDFA_8 cosmoCert_8) = true := by
  apply Bucket4Set.checkAll_of_checkRange
  have h_0_0 := checkRange_of_halves cosmoCert_8_p1_c0 cosmoCert_8_p1_c1
  have h_0_1 := checkRange_of_halves cosmoCert_8_p1_c2 cosmoCert_8_p1_c3
  have h_0_2 := checkRange_of_halves cosmoCert_8_p1_c4 cosmoCert_8_p1_c5
  have h_0_3 := checkRange_of_halves cosmoCert_8_p1_c6 cosmoCert_8_p1_c7
  have h_1_0 := checkRange_of_halves h_0_0 h_0_1
  have h_1_1 := checkRange_of_halves h_0_2 h_0_3
  exact checkRange_of_halves h_1_0 h_1_1

private theorem cosmoCert_8_p2 :
    cosmoCert_8.bad2.checkAll (checkP2Entry cosmoDFA_7 cosmoCert_8) = true := rfl

private theorem cosmoCert_8_check :
    cosmoCert_8.check cosmoDFA_7 cosmoDFA_8 = true :=
  CosmoStepCert.check_of_parts cosmoCert_8_init cosmoCert_8_p0
    cosmoCert_8_p1 cosmoCert_8_p2

/-- Day-8 inclusion step: every atomic factor of `audioactive u` for
`u ∈ cosmoDFA_7` (`u ∈ DayOne`) is accepted by `cosmoDFA_8`. -/
theorem cosmoStep_8_sound (u v : List Sym)
    (hu : cosmoDFA_7.acceptsNat (u.map fun a ↦ a.toFin.val) = true)
    (hu_day : u ∈ DayOne) (hv : IsAtomicFactor v (audioactive u)) :
    cosmoDFA_8.acceptsNat (v.map fun a ↦ a.toFin.val) = true :=
  CosmoStepCert.sound cosmoDFA_7 cosmoDFA_8 cosmoCert_8 cosmoCert_8_check
    rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    u v hu hu_day hv

end

end Papers.arxiv_2409_20341

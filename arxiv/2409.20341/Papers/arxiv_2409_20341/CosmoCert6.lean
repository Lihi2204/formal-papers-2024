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
# Cosmological Step Certificates (Day 6)

Kernel-verified `CosmoStepCert` inclusion proofs for Day 6
of Section 3.3 of `arXiv:2409.20341`.

## Main results

- `cosmoStep_6_sound`: atomic factors of `audioactive u` for `u ∈ D_5` lie in `D_6`.
-/

namespace Papers.arxiv_2409_20341

public section

private abbrev nd := NatTree.node
private abbrev lf := NatTree.leaf
private def cosmoCert6P0 : Bucket4Set where
  depth := 9
  isEmpty := false
  entryBits := 20
  entryMask := 0xfffff
  c1 := 413755003
  c2 := 1471840691
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd (nd (lf 0x388f5385461d1e7) (lf 0x411b6105a4)) (nd (lf 0x3858a094b80582d) (lf 0x38502)))
       (nd (nd (lf 0x14600) (lf 0)) (nd (lf 0x420711485e1047505069) (lf 0x3895b)))
    let t1 : NatTree :=
      nd
       (nd (nd (lf 0x414cb) (lf 0x3c8fc3c54d1449e05058)) (nd (lf 0x421b13c484091e3) (lf 0x3c591)))
       (nd
        (nd (lf 0x4506b144c010486) (lf 0x1d0c91094206153))
        (nd (lf 0x4887b41d17410fa0546d) (lf 0x10986)))
    let t2 : NatTree :=
      nd
       (nd (nd (lf 0x1c5b2) (lf 0)) (nd (lf 0x54eb) (lf 0x460714106b3c524104c0)))
       (nd (nd (lf 0x38877109e20500d) (lf 0x511a)) (nd (lf 0) (lf 0x41c223ca02)))
    let t3 : NatTree :=
      nd
       (nd (nd (lf 0x4186214942) (lf 0)) (nd (lf 0x1444210408) (lf 0x148fe)))
       (nd (nd (lf 0x39ccc) (lf 0x41c33411ab3ca1309014)) (nd (lf 0x410e21d0f2) (lf 0x455d845094)))
    let t4 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x3c4ec189bb1498110598))
        (nd (lf 0x3c42310554) (lf 0x184bb09968094240920a)))
       (nd (nd (lf 0x415141cc311445f10969) (lf 0x1d06805450)) (nd (lf 0x415dd) (lf 0x41dc305843)))
    let t5 : NatTree :=
      nd
       (nd
        (nd (lf 0x1494e09193) (lf 0x3c8f01887b1484109435))
        (nd (lf 0x38a071cdb50d07c) (lf 0x1d59b05090)))
       (nd
        (nd (lf 0x38529090a80506e) (lf 0x1442c0552a))
        (nd (lf 0x41d90410ee) (lf 0x39c0f149b409064)))
    let t6 : NatTree :=
      nd
       (nd (nd (lf 0x385a7108a7091264583b) (lf 0)) (nd (lf 0x4844d4213805130) (lf 0x90e2)))
       (nd (nd (lf 0x1487b10841) (lf 0x38434)) (nd (lf 0x188f9) (lf 0x3c4b2389bc1d4c8)))
    let t7 : NatTree :=
      nd
       (nd
        (nd (lf 0x49051149bb) (lf 0x3c95d389230d4dc))
        (nd (lf 0x411c1144bb1061610481) (lf 0x41d56411393842310509)))
       (nd (nd (lf 0x41d341d5e6185f8) (lf 0x3c8721045f)) (lf 0))
    let t8 : NatTree :=
      nd
       (nd (nd (lf 0x38540) (lf 0x455320957b)) (nd (lf 0) (lf 0x3c8e5)))
       (nd
        (nd (lf 0x41e0d091ee05912) (lf 0x1489c))
        (nd (lf 0x1d02a144a90909d) (lf 0x414d609883091aa05d8d)))
    let t9 : NatTree :=
      nd
       (nd
        (nd (lf 0x411163c43a1d450094c3) (lf 0x41009388bc144980943b))
        (nd (lf 0x1095e) (lf 0x41cef385510a12105096)))
       (nd
        (nd (lf 0x3852f144ba05074) (lf 0x458d0145c7))
        (nd (lf 0x42212410f43c95c) (lf 0x3c8d43c5251043c)))
    let t10 : NatTree :=
      nd
       (nd
        (nd (lf 0x454921d5fd) (lf 0x1d89f1060b0a070051ff))
        (nd (lf 0x3c845389a0) (lf 0x3889325957)))
       (nd
        (nd (lf 0x1850c1049800001) (lf 0x454b43843a))
        (nd (lf 0x259791d012) (lf 0x421634186d0d57b05dfa)))
    let t11 : NatTree :=
      nd
       (nd
        (nd (lf 0xd919) (lf 0x39ca414505))
        (nd (lf 0x495ea41032388601d152) (lf 0x3c86a3c5f81d9bd148f8)))
       (nd (nd (lf 0x41d3a1089c) (lf 0)) (nd (lf 0x4148b385e03844b0d8f7) (lf 0x411e9109ed104a9)))
    let t12 : NatTree :=
      nd
       (nd (nd (lf 0x108b90946205d1b05428) (lf 0x41ddf)) (nd (lf 0x41cb31c467108fd) (lf 0)))
       (nd (nd (lf 0x421b038a111cdc01c4cd) (lf 0)) (nd (lf 0x1c596) (lf 0x4216c3c4c41d12b)))
    let t13 : NatTree :=
      nd
       (nd
        (nd (lf 0x41dac4113b1055f) (lf 0x1d1a21d00d1c58514511))
        (nd (lf 0x384bd144481040e) (lf 0x1d0510914905d2c)))
       (nd (nd (lf 0x4207014533) (lf 0x3849b1c84914426)) (nd (lf 0x454d11c99a) (lf 0)))
    let t14 : NatTree :=
      nd
       (nd (nd (lf 0x411221d0ad) (lf 0x184de109ae)) (nd (lf 0) (lf 0x41cfb14897109f2)))
       (nd
        (nd (lf 0x454204157b05215) (lf 0x1d82d1d47e10599))
        (nd (lf 0x148b91087f05608) (lf 0x3c85b1da0605c59)))
    let t15 : NatTree :=
      nd
       (nd
        (nd (lf 0x189ef) (lf 0x414191c56d18533104bf))
        (nd (lf 0x1d1cb109bf) (lf 0x3c457145c20988f054a6)))
       (nd (nd (lf 0x3893f0d1490986d050d5) (lf 0)) (nd (lf 0x421213c47938983) (lf 0)))
    let t16 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x5088)) (nd (lf 0x5044) (lf 0x3c42c)))
       (nd (nd (lf 0x4915a3c94e1d9641d420) (lf 0x3c841)) (nd (lf 0x5d90) (lf 0x1c5201485b)))
    let t17 : NatTree :=
      nd
       (nd
        (nd (lf 0x41cae3c8f9389651d560) (lf 0x3c9811d5e8))
        (nd (lf 0x38554055dd) (lf 0x38a1014457)))
       (nd
        (nd (lf 0x1d9b91cd9c1093f09c46) (lf 0x4102e1d1d3144bd))
        (nd (lf 0x3c5281460e1447910983) (lf 0)))
    let t18 : NatTree :=
      nd
       (nd (nd (lf 0x9915061ce05c8a) (lf 0)) (nd (lf 0x104bd06212) (lf 0x454d93845f05139)))
       (nd
        (nd (lf 0x3c9bb) (lf 0x5d8e411db1049b))
        (nd (lf 0x3c4bb3861638481098f3) (lf 0x41d2c050d3)))
    let t19 : NatTree :=
      nd
       (nd (nd (lf 0x41d1b388a70608e) (lf 0x414b0)) (nd (lf 0x454a605da8) (lf 0x1d155)))
       (nd (nd (lf 0x3c87b38841) (lf 0x1c8a00911e)) (nd (lf 0x411ec) (lf 0x1c44d)))
    let t20 : NatTree :=
      nd
       (nd
        (nd (lf 0x3885e1d1501443a0902e) (lf 0x41cc21d587))
        (nd (lf 0x4204041c911d543) (lf 0x1055109c0705145)))
       (nd
        (nd (lf 0x454c31d9581052f) (lf 0x421b341c6f0d08a051ab))
        (nd (lf 0x1c48c1495c145ad) (lf 0x3c8fe14525095d809094)))
    let t21 : NatTree :=
      nd
       (nd (nd (lf 0x1d903) (lf 0x45147)) (nd (lf 0x1c5cc09476) (lf 0x384c0)))
       (nd
        (nd (lf 0x105840901d0552705178) (lf 0x148600506b))
        (nd (lf 0x95a5) (lf 0x4588341d8d10540)))
    let t22 : NatTree :=
      nd
       (nd
        (nd (lf 0x1d4e7) (lf 0x385a41cd01))
        (nd (lf 0x18525108600607105454) (lf 0x4958c1d8521d4a3145f8)))
       (nd (nd (lf 0x3c600149000914505c18) (lf 0)) (nd (lf 0x38475105e01044b051d4) (lf 0x420cf)))
    let t23 : NatTree :=
      nd
       (nd (nd (lf 0x41d0f1c570) (lf 0x3c49e)) (nd (lf 0x3c809050fa) (lf 0)))
       (nd
        (nd (lf 0x384862554a109a03c4c0) (lf 0x389421089309a05050d8))
        (nd (lf 0x3854f1d59f14889) (lf 0x38986054cb)))
    let t24 : NatTree :=
      nd
       (nd
        (nd (lf 0x418801d4801c8630518f) (lf 0x4208a41ca51d1de1454d))
        (nd (lf 0x3c53318a021448409078) (lf 0x3c4261d9801d08d14591)))
       (nd (nd (lf 0x41d31250df) (lf 0x3c5111d527)) (nd (lf 0x41215389d73840e) (lf 0x1046c)))
    let t25 : NatTree :=
      nd
       (nd (nd (lf 0x4850b3c438388b9) (lf 0)) (nd (lf 0x388fd185981052405d35) (lf 0x1095b)))
       (nd
        (nd (lf 0x1058a091b8) (lf 0x1d1cd0d8430945a05d13))
        (nd (lf 0x1d1890d0a1091fc) (lf 0x18969108f510546)))
    let t26 : NatTree :=
      nd
       (nd (nd (lf 0x4858538524) (lf 0x3c44f38415)) (nd (lf 0) (lf 0x2551d098cb)))
       (nd (nd (lf 0x1d487) (lf 0x14a13)) (nd (lf 0x389bf1d87a18a09) (lf 0x3c5c2)))
    let t27 : NatTree :=
      nd
       (nd (nd (lf 0x3857710877090f6) (lf 0x389ae)) (nd (lf 0x1050c) (lf 0x3c89714a02)))
       (nd
        (nd (lf 0x4100d) (lf 0x41095385991452400402))
        (nd (lf 0x455cf3c8b93887f) (lf 0x108dd0588005122)))
    let t28 : NatTree :=
      nd
       (nd
        (nd (lf 0x389ed384a9) (lf 0x148f0))
        (nd (lf 0x4106e3889c10a0705032) (lf 0x384651d4301d1061c813)))
       (nd
        (nd (lf 0x494f74148310529) (lf 0x450123c5050904a))
        (nd (lf 0x388360900605510) (lf 0x410903c8f81d01b11c0f)))
    let t29 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x41da93860b)) (nd (lf 0x385c71d04e) (lf 0x1d50a0957d)))
       (nd (nd (lf 0x384981d4e814423) (lf 0x41450)) (nd (lf 0x5021) (lf 0x418433c9d21d41f)))
    let t30 : NatTree :=
      nd
       (nd (nd (lf 0x3c5f3) (lf 0x488a0)) (nd (lf 0) (lf 0x1042305885054d6)))
       (nd (nd (lf 0x41141) (lf 0x14872095fb)) (lf 0))
    let t31 : NatTree :=
      nd
       (nd
        (nd (lf 0x454501c56a) (lf 0x411743c49810434098d0))
        (nd (lf 0x411303895e050f4) (lf 0x41021144b2109bc)))
       (nd
        (nd (lf 0x385051d4d0) (lf 0x3c5c72510d059c5))
        (nd (lf 0x1d0550543d) (lf 0x3843c1d83b105a706167)))
    let t32 : NatTree :=
      nd
       (nd (nd (lf 0x3c9b41c5ca) (lf 0x411d43c8a705ca5)) (nd (lf 0x3860f) (lf 0x388b1)))
       (nd (nd (lf 0x104b6) (lf 0x805)) (nd (lf 0x41454050ee) (lf 0)))
    let t33 : NatTree :=
      nd
       (nd
        (nd (lf 0x3ca0905514) (lf 0x38598))
        (nd (lf 0x4508a1d51f14809) (lf 0x45a05410d8385dc05dc3)))
       (nd (nd (lf 0x38969) (lf 0x14438)) (nd (lf 0x385fe108fe1054f) (lf 0x3c8da104c7)))
    let t34 : NatTree :=
      nd
       (nd (nd (lf 0x3c9863841e) (lf 0)) (nd (lf 0x41527411781097c051c1) (lf 0x5d56)))
       (nd
        (nd (lf 0x388fc1c54c05d34055d6) (lf 0x1d0e1))
        (nd (lf 0x414c11d44c145a1) (lf 0x3850910809)))
    let t35 : NatTree :=
      nd
       (nd
        (nd (lf 0x490684502e01003) (lf 0x3c9691c604))
        (nd (lf 0x494a3490ac1d58c1cc99) (lf 0x4216741145)))
       (nd
        (nd (lf 0x4919706138) (lf 0x3c5541081a0602b055a3))
        (nd (lf 0x1446110427) (lf 0x3c5981d4191085e0983b)))
    let t36 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c5f91c429148f905862) (lf 0x1c536))
        (nd (lf 0x45c461d86d1c81c105d9) (lf 0x148b510a101087b)))
       (nd
        (nd (lf 0x490c93c9421c907) (lf 0x3c486105b705c33))
        (nd (lf 0x3859d3840814528050e2) (lf 0)))
    let t37 : NatTree :=
      nd
       (nd (nd (lf 0x25543) (lf 0x410883c5c60d145)) (nd (lf 0x41044) (lf 0x145e005c22)))
       (nd
        (nd (lf 0x94dc0912d) (lf 0x4505c109bb1060c0a071))
        (nd (lf 0x491e73845d105c8) (lf 0x3c5a41d5ba104bb050af)))
    let t38 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x5957)) (nd (lf 0x384db1042c05cc2) (lf 0x1895c)))
       (nd (nd (lf 0x4208e) (lf 0x1d15a)) (nd (lf 0x41da809862) (lf 0x907c)))
    let t39 : NatTree :=
      nd
       (nd
        (nd (lf 0x45915421ce41c8a0906b) (lf 0x25852108f90513e))
        (nd (lf 0x1d1d11486a05d17) (lf 0)))
       (nd
        (nd (lf 0) (lf 0x3850e1d1af05053))
        (nd (lf 0x458f3384ca1d16b) (lf 0x41d75410d3108d709480)))
    let t40 : NatTree :=
      nd
       (nd (nd (lf 0x5dac) (lf 0x490ad09037)) (nd (lf 0x3c9f2) (lf 0x455fb1450c05ce3)))
       (nd
        (nd (lf 0x4947e3855f1852406070) (lf 0x1cd441895b))
        (nd (lf 0x410963c448094d1) (lf 0x3c87f1d13710601)))
    let t41 : NatTree :=
      nd
       (nd (nd (lf 0x3ca03389c9098f7061b0) (lf 0x4143d25980)) (nd (lf 0x1d519) (lf 0x616c)))
       (nd (nd (lf 0x10505) (lf 0x388561d4f71047d09919)) (nd (lf 0x389e21d9f705ddf0513d) (lf 0)))
    let t42 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x388d41082505419)) (nd (lf 0x1c4e01446c10976105c7) (lf 0x410ea38918)))
       (nd (nd (lf 0x90c6) (lf 0x384bf1d839)) (nd (lf 0x6121) (lf 0x1cdf5149d2)))
    let t43 : NatTree :=
      nd
       (nd
        (nd (lf 0x1c4f11447d094200557b) (lf 0x454e4414aa1d979))
        (nd (lf 0x410b7388e510836) (lf 0x48596389f210594)))
       (nd (nd (lf 0x1495b10572) (lf 0x484671046505cfb)) (nd (lf 0x38a141d17110965) (lf 0x1d957)))
    let t44 : NatTree :=
      nd
       (nd (nd (lf 0xd8d0) (lf 0x10482)) (nd (lf 0x451b810982) (lf 0x4545a41d131d5c5)))
       (nd (nd (lf 0x490c3144de05d3a) (lf 0x3c9c4)) (nd (lf 0x41d353c43c0548b) (lf 0x51e9)))
    let t45 : NatTree :=
      nd
       (nd
        (nd (lf 0x418ed4118f1044f) (lf 0x25106094b4))
        (nd (lf 0x495f645078109d7) (lf 0x145da0586d)))
       (nd
        (nd (lf 0x39cd21891c1057e) (lf 0x2501b149ef))
        (nd (lf 0x418cb105c2051b601c04) (lf 0x9492)))
    let t46 : NatTree :=
      nd
       (nd (nd (lf 0x41c2f3c85e1057705e0d) (lf 0x4109a25430)) (nd (lf 0x3c8be) (lf 0x1491c10533)))
       (nd (nd (lf 0x450f61c96e) (lf 0x3c89c)) (nd (lf 0x45c473c4a91090409532) (lf 0x459a510a11)))
    let t47 : NatTree :=
      nd
       (nd (nd (lf 0x384e6) (lf 0x4557d)) (nd (lf 0x9d4b) (lf 0x458cb384a21c9e5)))
       (nd (nd (lf 0x3c4ba185da) (lf 0x5cef)) (nd (lf 0x1444f1041505009) (lf 0x1c5d005116)))
    let t48 : NatTree :=
      nd
       (nd
        (nd (lf 0x41c59384bb) (lf 0x494e7385c809147))
        (nd (lf 0x385841d00b188f8148be) (lf 0x3c860389bb3860c)))
       (nd (nd (lf 0) (lf 0x1c5610905c055eb)) (nd (lf 0x1cd8b) (lf 0x3c5e01d5f61c410)))
    let t49 : NatTree :=
      nd
       (nd (nd (lf 0x104e6) (lf 0x61b305c6f)) (nd (lf 0x4586d385d9) (lf 0x3c8b53887b104a205cb3)))
       (nd (nd (lf 0x61b10604005c91) (lf 0x385b71d0c3)) (nd (lf 0x45d4b3c5ad) (lf 0x4588f414a6)))
    let t50 : NatTree :=
      nd
       (nd (nd (lf 0x42809388d705d0f) (lf 0x517a)) (nd (lf 0x1d1971c5f0) (lf 0x51be)))
       (nd (nd (lf 0x11cd2) (lf 0x388f905d31)) (nd (lf 0x495ba) (lf 0x3c45f05d75)))
    let t51 : NatTree :=
      nd
       (nd (nd (lf 0x3c60e) (lf 0x184ba149c4)) (nd (lf 0x3842c1443c) (lf 0x144c4060cf)))
       (nd (nd (lf 0x3c9001c8c5) (lf 0x1d0ab)) (nd (lf 0x1d4160d4c3) (lf 0x145f3)))
    let t52 : NatTree :=
      nd
       (nd
        (nd (lf 0x14a03109c9099a6) (lf 0x3c46138427108bc054b0))
        (nd (lf 0x41074094a6) (lf 0x3881a)))
       (nd (nd (lf 0x491d31d0ea) (lf 0x10856)) (nd (lf 0x149e1051ec) (lf 0x461211d5ea148d406809)))
    let t53 : NatTree :=
      nd
       (nd
        (nd (lf 0x1c58809108) (lf 0x45037051db))
        (nd (lf 0x3897c06163054c1) (lf 0x41ce31d5951487f)))
       (nd
        (nd (lf 0x451ee41912149f2) (lf 0x1d4661c959148e5094d9))
        (nd (lf 0x4509d3c5a11c566) (lf 0x451aa38809)))
    let t54 : NatTree :=
      nd
       (nd (nd (lf 0x4113d) (lf 0x11ca4)) (nd (lf 0x108e5) (lf 0)))
       (nd (nd (lf 0x384b6) (lf 0)) (nd (lf 0x418851d54a10a140d9a6) (lf 0)))
    let t55 : NatTree :=
      nd
       (nd (nd (lf 0x513b) (lf 0x460701043a0502e)) (lf 0))
       (nd
        (nd (lf 0x148450908a) (lf 0x3c4bd10918))
        (nd (lf 0x388fe1c43e108d401409) (lf 0x41dfa3c9e1384c705cae)))
    let t56 : NatTree :=
      nd
       (nd
        (nd (lf 0x14a09058ed) (lf 0x385c21d0ce148fc4146d))
        (nd (lf 0x3857e) (lf 0x421533c9ef105dc)))
       (nd
        (nd (lf 0x3844f1c992) (lf 0x41058))
        (nd (lf 0x105fe09012058cb) (lf 0x3c5da1d0ac1c40a148da)))
    let t57 : NatTree :=
      nd
       (nd (nd (lf 0x5483) (lf 0x384820d57f)) (nd (lf 0x4182d389821d0df) (lf 0x3c889)))
       (nd (nd (lf 0x3c4de1060f) (lf 0x494d005da9108b110502)) (nd (lf 0x41069148a7) (lf 0x1d9f4)))
    let t58 : NatTree :=
      nd
       (nd (nd (lf 0x1cc7f09450090a1) (lf 0x1496905174)) (nd (lf 0x9843) (lf 0x4904e1d52e)))
       (nd (nd (lf 0x11ccc0957f) (lf 0x494e814554)) (nd (lf 0x1c4ff) (lf 0x1d44314598)))
    let t59 : NatTree :=
      nd
       (nd (nd (lf 0x450a8108fc05141) (lf 0)) (nd (lf 0x9c47) (lf 0x3c91c385331d03f099a5)))
       (nd (nd (lf 0x415d6) (lf 0x4111a)) (nd (lf 0x389040509a) (lf 0x1d51d1c87b1041e05c2f)))
    let t60 : NatTree :=
      nd
       (nd
        (nd (lf 0x388dd) (lf 0x18600145c6094e4054aa))
        (nd (lf 0x3c95b385721d42d050b7) (lf 0x4152a1c4e905573)))
       (nd
        (nd (lf 0x3c47d) (lf 0x1d1f10d4b805095))
        (nd (lf 0x3850c1c50b1045d095cf) (lf 0x3c442385941d5e4145a4)))
    let t61 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x3882514486051d5)) (nd (lf 0x3c46c38976149861059d) (lf 0x45968)))
       (nd (nd (lf 0) (lf 0x50ea)) (nd (lf 0x49480144ec) (lf 0x145f9)))
    let t62 : NatTree :=
      nd
       (nd (nd (lf 0x1cc73) (lf 0x1495d10923)) (nd (lf 0) (lf 0x3c50c05017)))
       (nd (nd (lf 0xc0c) (lf 0x1050e0913c)) (nd (lf 0x104ca0608a) (lf 0x386013846c1d10d)))
    let t63 : NatTree :=
      nd
       (nd (nd (lf 0x41d8e1c99e0916f) (lf 0x41957)) (lf 0))
       (nd (nd (lf 0x1d011104db) (lf 0x3847d)) (nd (lf 0x458621d948) (lf 0x419c51d162)))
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

private def cosmoCert6P1 : Bucket4Set where
  depth := 9
  isEmpty := false
  entryBits := 35
  entryMask := 0x7ffffffff
  c1 := 861739165
  c2 := 397398877
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd
        (nd (lf 0x1ffac48a2803bc8467) (lf 0x1f973a0240232f25a40465e472808cbc8b9))
        (nd (lf 0x8cbc8da) (lf 0x4647288d806884209408886c68008cbc8f0)))
       (nd
        (nd (lf 0x15b4a47c004145012) (lf 0x42850a3a83b4a146d830b4a47c003bc904e))
        (nd (lf 0x22973b290234a146ad271428ba02b69495b) (lf 0x41050a2e85846255f4819ca2d68ed2851c1)))
    let t1 : NatTree :=
      nd
       (nd
        (nd (lf 0x3a47293883f2e731fc405ce63f8041454c3) (lf 0x1ff9608170041454d9))
        (nd (lf 0x4f6e731fc6edce63f808cbc505) (lf 0xffcb04504e7dce63f8041454e4)))
       (nd
        (nd (lf 0x1ff960e7189e285058) (lf 0x161c4e4814398a02))
        (nd (lf 0xce5ceab0080b9d59f) (lf 0x8cbc89c)))
    let t2 : NatTree :=
      nd
       (nd
        (nd (lf 0x101738b641c8a185b00161c50a002c389bc) (lf 0xffc7181c0405ce2b80143989bb))
        (nd (lf 0x161c4af0cb28616c) (lf 0x2c384c7)))
       (nd
        (nd (lf 0x1e4209767a4841764035d2cbc8010c102e) (lf 0x218436601c6253900086087a0010c1044))
        (nd (lf 0x6ca16188008608a08010c100d) (lf 0x20142c368010c10d3)))
    let t3 : NatTree :=
      nd
       (nd
        (nd (lf 0x9004250ed1e10850898e285d13) (lf 0x287309bc048842374cf142e5293db9d59b))
        (nd (lf 0x10ca170cc271084300a9285ca5) (lf 0x2784211fc4dca172940161c2ee002c38584)))
       (nd
        (nd (lf 0x39f73ab366284250ecbd084a1d8041451aa) (lf 0x1633949e1))
        (nd (lf 0x676e72648039428068ddb9c992) (lf 0)))
    let t4 : NatTree :=
      nd
       (nd
        (nd (lf 0x819ca43f8ee39485e) (lf 0x12d39487f))
        (nd (lf 0x24031322a11ce521780465e227808cbc423) (lf 0x1ffac4a6e00f210529)))
       (nd
        (nd (lf 0x3344239484988472902c084825004145c46) (lf 0x2182234ffc71632c5e108e5209d189037))
        (nd (lf 0x32ca142dd04942eef992285da8) (lf 0x994285b832285d3a)))
    let t5 : NatTree :=
      nd
       (nd
        (nd (lf 0x444e51300639430b380d49d0ac) (lf 0x24650a22c376e745ac5da4e856014398969))
        (nd (lf 0x23e4211ae308e513b089142e4501c394426) (lf 0x16893a1582a0625298520c4a53041109435)))
       (nd
        (nd (lf 0x3a4728b42864a1632c98942c658010c11ec) (lf 0x45650b1966c4841674a90428df008cbc8be))
        (nd (lf 0x31c50b1965c0a142dcb01082ce808cbc85b) (lf 0x496420c2c8b084182d04142c65808cbc845)))
    let t6 : NatTree :=
      nd
       (nd
        (nd (lf 0x4964210bc376e746bc0465e504a27b9d1f1) (lf 0x3ae50a01204443530c1e90842f01439850c))
        (nd (lf 0x2ed73a35e4b48421fce810842f1d3285122) (lf 0x1e4210fe544841650ce5ce895808cbc9d2)))
       (nd
        (nd (lf 0x1bb739b6a168a152c0cedce6da84fb9c863) (lf 0x1e250a244688e5235000860a58003bc90ac))
        (nd (lf 0x10694280491d285122) (lf 0x125285122)))
    let t7 : NatTree :=
      nd
       (nd
        (nd (lf 0x7688410f0b214289104e21043c) (lf 0x7fe5823d87708413009e108260008cbc5c6))
        (nd (lf 0x1e04208ba03c8413007d90821e1be285c2f) (lf 0x38050a2440232f10f02310822e808cbc54d)))
       (nd
        (nd (lf 0x2221b08600b0e23940161c45c802c38809) (lf 0x2c38877))
        (nd (lf 0x1209082d21ce10916f) (lf 0x7fe583a74904842024035ce205002c38856)))
    let t8 : NatTree :=
      nd
       (nd
        (nd (lf 0x14450c19e202e715b40d9430200010c1843) (lf 0x58711ba00b0e22c400860c428010c182d))
        (nd (lf 0x101738a4000b0e26b8f15ce29b002c388fe) (lf 0x39f738ada636a75528f2dce27f802c388bc)))
       (nd
        (nd (lf 0x3d44210bc01484102001de4ac60010c21b0) (lf 0x1702142bca9042af589b210434))
        (nd (lf 0xaa31388e03c8414140465e3000010c2163) (lf 0x12773a2aa00b0e26fc091082510010c2121)))
    let t9 : NatTree :=
      nd
       (nd
        (nd (lf 0x45f73a3bc0852721ec8490845c8812108e5) (lf 0xb24210ee03c842394c1908472803bc8596))
        (nd (lf 0x77929ce6c4842680079084af16c210877) (lf 0x119793763c08423941c1084b4802c384bb)))
       (nd
        (nd (lf 0x2737392dc376e726686edce4b7045085053) (lf 0x218392205c6260ec035d2a8e9cfb9c99a))
        (nd (lf 0x3643130766842146f8bb5ce4b70010c1d8e) (lf 0x2221aaf63f2e726687d90842f080b9c99a)))
    let t10 : NatTree :=
      nd
       (nd
        (nd (lf 0xffc71530c5f9ca4780bb49d58c) (lf 0x7fe5843607852756305a24ea7380d49d58c))
        (nd (lf 0x1027291ca0232f13b00465e2600bb49d4e7) (lf 0x2c67291ca2ace5239406a4ea739b33948e5)))
       (nd
        (nd (lf 0x148313196110e5216c900c484e8071890a8) (lf 0))
        (nd (lf 0x301890a8) (lf 0x628424478bd084863150109108)))
    let t11 : NatTree :=
      nd
       (nd
        (nd (lf 0x22a728a0a25ca142552214287105a285074) (lf 0x1da50a28a3006252d0b19ca282981285145))
        (nd (lf 0x244211723c08418044694287100414505c) (lf 0x25c50a0d2448a142549714284a856285069)))
       (nd
        (nd (lf 0xffcb077e80086090a808cbc4a9) (lf 0x876e74144875ce462808cbc87f))
        (nd (lf 0x280e522f85f10823a808cbc8f8) (lf 0xffd6241f04d5ce828808cbc85e)))
    let t12 : NatTree :=
      nd
       (nd
        (nd (lf 0x202e747340465e4e2002c3843c) (lf 0x465e47f0041458f3))
        (nd (lf 0x32286071) (lf 0x2c3845d)))
       (nd
        (nd (lf 0x7c3121140ada525a406a4e8e9803bc9051) (lf 0x3ac728b8c01ae7204c00860e718010c1c33))
        (nd (lf 0xb08c4aec02b69491c) (lf 0x266420a5e58ce51718405ce8b88010c1cc2)))
    let t13 : NatTree :=
      nd
       (nd
        (nd (lf 0x6450b9c60232f12ec035d2c29003bc947e) (lf 0x2c04208462a8a1738c06a4eaf5008cbc5ad))
        (nd (lf 0x46c84108c7d90821187f210423) (lf 0x1197897a00ef25200020a2a68803bc94f7)))
       (nd
        (nd (lf 0) (lf 0x33b73ab2a850a1738c75884871002c3885e))
        (nd (lf 0x3c173abc88b84243888a5ce266802c3887f) (lf 0xc79084c184fb9c43e)))
    let t14 : NatTree :=
      nd
       (nd
        (nd (lf 0xe450c3624b4e5113cb19ca25e80d49d4e8) (lf 0x1a93a0a2640a141b8020a30380143988f8))
        (nd (lf 0x7fe58398466ca186c45794284d05328506e) (lf 0x17e728964250e5108dffac4c68002c3855f)))
       (nd
        (nd (lf 0x45650a94c77c841610a99082ee099210481) (lf 0x58711fa5f0a1655c008608f48010c1139))
        (nd (lf 0x5b0841770781082ee0ec210584) (lf 0x8442083cffcb08485ff9608220b03948da)))
    let t15 : NatTree :=
      nd
       (nd
        (nd (lf 0x18250b96678527456892942e59802c38524) (lf 0x22072890c4e08426f127142a53002c38616))
        (nd (lf 0x7fe5821f43c08424600161c305802c3852f) (lf 0x218294c590a172cc08886abf802c3859d)))
       (nd
        (nd (lf 0x17693a2b47d8a1529806a4ea7b98e2854a6) (lf 0x7fe582234820a152981f0c4c68003bc91d3))
        (nd (lf 0x41e3130c40852751f80e1ca4229bf3948d4) (lf 0x2c23130c4308e52114520c4c36a192854a6)))
    let t16 : NatTree :=
      nd
       (nd
        (nd (lf 0xb0e128904142eba814398598) (lf 0x11a50bb583186243d8fb142eba802c38599))
        (nd (lf 0x458421420676e7458858842a880ad109064) (lf 0x21050c27028462417019142ed6002c385a4)))
       (nd
        (nd (lf 0x1423131a058ce523f05da4ea74094394841) (lf 0x7fe5842702986261b4409ca47e0fcb9d83b))
        (nd (lf 0) (lf 0x10c2138)))
    let t17 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe38b1a07a88417081c1082aa008cbc86a) (lf 0x10a9082db802c38969))
        (nd (lf 0x12610830798e28506b) (lf 0x41a50c2707d8a141adff8e2c369b21895d8)))
       (nd
        (nd (lf 0x7feb132322b0a142584694285b81110d919) (lf 0x4847288d84b8a14259ff960e17bff2c1cb3))
        (nd (lf 0x704210f61c8a142dc4c10843d802c389f2) (lf 0x24250a1b0074e510b00465e24f050394461)))
    let t18 : NatTree :=
      nd
       (nd
        (nd (lf 0xada527bd08084ad280414508a) (lf 0x33650d0123f2e767dd159428f6080b9d9f7))
        (nd (lf 0x2397392b21c8a1822800860e598010c1c2f) (lf 0x422728be66cce517e4c6d4ecab8a3210482)))
       (nd
        (nd (lf 0x41a50d012776e7454026943404808cbca02) (lf 0x2364210823ec8421040465e4ae87f210841))
        (nd (lf 0x944210822e6e742ac0465e4f090c28608a) (lf 0x2c042108224ee742ac020a2cb4002c3849b)))
    let t19 : NatTree :=
      nd
       (nd
        (nd (lf 0x74ca182280161c453802c3887b) (lf 0x76ca18228cd943045006ba554a))
        (nd (lf 0x10b9430451d728608a) (lf 0x4762123f8650a1a02415b4a286002c3889c)))
       (nd
        (nd (lf 0x11978a4a00ef253a051143404832286809) (lf 0x229739a88202e735100fdce63980f21046c))
        (nd (lf 0x3a842090416484112c0465e2f000414557d) (lf 0xd74a20c796e736702610823603821046c)))
    let t20 : NatTree :=
      nd
       (nd
        (nd (lf 0x1e04210ee2ac8412a40161c2040010c1074) (lf 0x70420a1803c8412fc8490823e8010c1032))
        (nd (lf 0x21a4209943bc21582001de4afb003bc850b) (lf 0x2762128c40488411f40086084a80d49d5f6)))
       (nd
        (nd (lf 0xb11ca404806ba510d) (lf 0x2c4728b483f2e737000a1cc4ae006ba501b))
        (nd (lf 0xffc7151681b1ca4048143988f9) (lf 0x7fe5840e0478847348405ce2e6017189420)))
    let t21 : NatTree :=
      nd
       (nd
        (nd (lf 0x161c2dba27b9da06) (lf 0x3ff2c1d35))
        (nd (lf 0) (lf 0x27462623c251082118010c1cfb)))
       (nd
        (nd (lf 0x2664212ca2c88424601c1084c30010c1454) (lf 0x1503140e01506281c0900c5038002c38546))
        (nd (lf 0x2a64210ee050e6256c0161c22f8010c148b) (lf 0xaa3140e01446281c0708c5038002c38475)))
    let t22 : NatTree :=
      nd
       (nd
        (nd (lf 0x42c3123dc778a172950edcea21893b9d42d) (lf 0x8bee7510c5cdcea1684110901d))
        (nd (lf 0x41450a2f00043046ac93b4a29211ab9d51f) (lf 0x43045e113dceafe92f694524)))
       (nd
        (nd (lf 0x7feb12292ffcb04255ff9608349c0285178) (lf 0x9f73993203527142c020a2a530010c2040))
        (nd (lf 0x184285178) (lf 0x7fe5821c4838e52618ee108292008cbc438)))
    let t23 : NatTree :=
      nd
       (nd
        (nd (lf 0x10173b2908b6e743c8035ce805804145915) (lf 0))
        (nd (lf 0x22d73a1e40444345240465e453808cbc87b) (lf 0x7fe5829163c08421fc8e5ce2900fcb9c520)))
       (nd
        (nd (lf 0x7fe38a1502cca1434c2c084a3b004145037) (lf 0x37e728b8e260e51430191428bc002c39cd2))
        (nd (lf 0x34050a3b640ce514300161c2848cab9d957) (lf 0x3c4a145e00161c4d0137285178)))
    let t24 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe583b1a4f6e766f5ff8e284500414509d) (lf 0x464728bc073ee766f47894289c803bc90ad))
        (nd (lf 0x700a144e4b81428f48041450a8) (lf 0x33c50a272648a144e47e5cecde880b9d9bd)))
       (nd
        (nd (lf 0x9cdce89b808cbc8b5) (lf 0xcab9d0ea))
        (nd (lf 0x604a155ecbb5ce89b8a1189492) (lf 0x37e4211a803c8423500465e4c30041458cb)))
    let t25 : NatTree :=
      nd
       (nd
        (nd (lf 0x4202123c63f2e7566c405ceacd802c38836) (lf 0x426d28b304bda51660520c4c4182b694598))
        (nd (lf 0x58710824e6e751406edceacd9d4211cd2) (lf 0x32373a8a0202e757a0cd108e690fcb9d5e8)))
       (nd
        (nd (lf 0x21850d012420a1a0240465e286003bc94a3) (lf 0x13c50d0121c8a1a025ff8e2e23132286809))
        (nd (lf 0x30250b0860232f171ceb1ca4f08041454b4) (lf 0x18e50d012ffcb08849ff9608d5808cbc47d)))
    let t26 : NatTree :=
      nd
       (nd
        (nd (lf 0xb450b1da01ae96600008608e08010c113d) (lf 0x2d8420c027b48415c8d89082a30e1189c46))
        (nd (lf 0x31e420aa22a06271182a0c4e230010c1174) (lf 0x8f08418300b5cec1c8010c11b6)))
       (nd
        (nd (lf 0x3c57392dc0d8e511f44e8c4a2d002c38976) (lf 0x3d67288906cce51120405ce2e8002c38a10))
        (nd (lf 0xfcb9c5d0) (lf 0x44f738be0588e511f4101ca224002c3893f)))
    let t27 : NatTree :=
      nd
       (nd
        (nd (lf 0x1e04209b6910a174d4c8142a550c42854aa) (lf 0x3cb7392dc3bc2147fc06a4ea518010c1d8d))
        (nd (lf 0x6f8a141a4259ca4350010c1d56) (lf 0xbb9430380532854aa)))
       (nd
        (nd (lf 0x48850b9c675ca17308e9942e6119b285cc2) (lf 0x5870c1e00b0e136c0161c2998010c1da8))
        (nd (lf 0x6450ba6a03c84260846942e71802c38554) (lf 0xe450b984ffcb045d00161c2e1002c384e6)))
    let t28 : NatTree :=
      nd
       (nd
        (nd (lf 0x22642399841c8473300b8c4809016b9d41f) (lf 0x1ffac4a5c072285d8e))
        (nd (lf 0x4884248d22142ed601fb9d44c) (lf 0x7feb12986ffcb0632ccd942ec719a211ccc)))
       (nd
        (nd (lf 0xffcb0859c0a1cc25d080b9d82d) (lf 0x220729138862e760b40465e24c008cbc46c))
        (nd (lf 0x48472914e8c8e5229c0a90840d008cbc461) (lf 0xffcb045e1089ca44e02149c44d)))
    let t29 : NatTree :=
      nd
       (nd
        (nd (lf 0x7feb1214213ee740fc088868508041458d0) (lf 0x21e72898827ee741540465e420804145862))
        (nd (lf 0x114942ed6004145883) (lf 0xb0e256c0465e47e00414586d)))
       (nd
        (nd (lf 0x7fe583914ffc7140dc405cec368722861b0) (lf 0x32850c3604806253641f0c4a61a3eb9d86d))
        (nd (lf 0x26450c2c61c8a1858c221ca21c00d49d0c9) (lf 0x1069430d80301894e4)))
    let t30 : NatTree :=
      nd
       (nd
        (nd (lf 0x3bc90c9) (lf 0x176b9c536))
        (nd (lf 0x1f973933c202e72678f15ce8d7914b9c907) (lf 0x2fa10a27c0ada5280800860e9d0010c1c8a)))
       (nd
        (nd (lf 0x465e4f7802c384bf) (lf 0x13c50b8b206ca170880161c25480f2105e0))
        (nd (lf 0x26153a1be44084227007908453802c384ca) (lf 0x5870ae42b8842270020a2d02802c3850c)))
    let t31 : NatTree :=
      nd
       (nd
        (nd (lf 0x587381e1c8a181c019143038002c38918) (lf 0x122143038002c38986))
        (nd (lf 0x273738acc376e715980161c4918010c18cb) (lf 0x31b53aa865d6a7550c46943038002c38965)))
       (nd
        (nd (lf 0x2f642098e47c84126c6edce29b008cbc5c2) (lf 0x3cb73a35e796e714d8f05cecfa0010c2167))
        (nd (lf 0x232f17e40465e2d0803bc844d) (lf 0x1d8420a1281c841674405ce6e00041455d8)))
    let t32 : NatTree :=
      nd
       (nd
        (nd (lf 0x232f280c0161c227802c38423) (lf 0x161c25e802c38465))
        (nd (lf 0x2183c1a5f88425d8405ce2a6002c38486) (lf 0x7fe583b58862e71530e890849f80f2108fd)))
       (nd
        (nd (lf 0x21828328b6e765907784287d0010c1d90) (lf 0x15b4a25d1dc2108fe))
        (nd (lf 0x636a765e4bad4ecbc8010c1d17) (lf 0)))
    let t33 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c8423f8bc9428a08122104e6) (lf 0x1a938b2c01ae9655c01de443d8010c1090))
        (nd (lf 0x5870858ffcb0476c1c10829981a210415) (lf 0x11978b4832ae713a45910826d803bc95ba)))
       (nd
        (nd (lf 0x2e8e510f00161c2cc002c389bb) (lf 0x98942877002c388f5))
        (nd (lf 0xa1cc43d802c38942) (lf 0x8d5ce270002c388d4)))
    let t34 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe5821b012084117c10a4e82700d49d04e) (lf 0x7fe583b20314e514a04e1ca22b819109424))
        (nd (lf 0x43250a0d65b084117c8414287d0ee3945c2) (lf 0xffcb0745d1514287d20e394554)))
       (nd
        (nd (lf 0xb0e10d099142e96016b9d011) (lf 0x8cbc860))
        (nd (lf 0x7fe38b11e4b484113c8b5ce2788af285912) (lf 0xffc7152980465e44b8010c11db)))
    let t35 : NatTree :=
      nd
       (nd
        (nd (lf 0x49c50bb867d8a1770c409082828cb285d34) (lf 0x42e50bbf42906242504d5cea40015211c0f))
        (nd (lf 0x10edcea40115210505) (lf 0x864a1770c39142e9a04a211c0f)))
       (nd
        (nd (lf 0x5f0a1549c921ca4c080d49d5ba) (lf 0x8cbc45f))
        (nd (lf 0x4c4a154a8921ca2a68f0210893) (lf 0x191430d9816b9cc31)))
    let t36 : NatTree :=
      nd
       (nd
        (nd (lf 0x23973a0245fca144f4405ce8e8bff2c1096) (lf 0x1da50abba0232f13780465e259008cbc486))
        (nd (lf 0x10173a0247b484268006a4e2c28010c208e) (lf 0x1a9388ceffcb042ddff96089dbff2c21ce)))
       (nd
        (nd (lf 0x22973aa1443ae75320405ceaf3080b9d50a) (lf 0x36431237000430532c51142a6582b694533))
        (nd (lf 0x3462122785846246e030b4a25d002c38860) (lf 0x31810a2764ec4244982e90825b217285044)))
    let t37 : NatTree :=
      nd
       (nd
        (nd (lf 0x42c312bf63bc2141100161c2a88010c1cae) (lf 0xcc8428220382108a7))
        (nd (lf 0x1de10a27683c62573cf39ca2c8880b9c907) (lf 0x7fe583aea54821411026108453832286121)))
       (nd
        (nd (lf 0x1f97392b20232f2400b81428220041459a5) (lf 0x4647289765f0a143a80465e4f9008cbc942))
        (nd (lf 0x48850c242202e725640465e509a14286121) (lf 0x924a143e89854ecab98da9d0df)))
    let t38 : NatTree :=
      nd
       (nd
        (nd (lf 0x3b84212b66c48425f0600c483c002c38505) (lf 0x1dc2109c9))
        (nd (lf 0x39a4212b664c6284840a1cc292802c38594) (lf 0xaa3142420444353700161c2bf0010c15d6)))
       (nd
        (nd (lf 0xd49d480) (lf 0x7fe58411c3006263cc4e1ca4448010c1dac))
        (nd (lf 0x58711ae16ce522d420142a280010c1d75) (lf 0x8d5cecac007285419)))
    let t39 : NatTree :=
      nd
       (nd
        (nd (lf 0x8a8a18848008608980010c10d8) (lf 0x1e420a9e004304258008608770010c2212))
        (nd (lf 0x3a2420a040043087380086089d8010c10b7) (lf 0x77084169c0161c294803bc8585)))
       (nd
        (nd (lf 0x1567289526cce512a455142871164285044) (lf 0x6450a1c40c8a1411000860871002c389d7))
        (nd (lf 0x14a50a088202e760e426942822199285044) (lf 0x1483129a207ee740a80161c4f11db285044)))
    let t40 : NatTree :=
      nd
       (nd
        (nd (lf 0x14c3128a0ffcb071646214287a02b69487b) (lf 0x7fe5838de600a1854c520c4a28002c38a11))
        (nd (lf 0x17c421162120e5117c0a1cc4f7923286153) (lf 0x2f17389feffd62669808886cd3249286153)))
       (nd
        (nd (lf 0x306420afcffcb0520c76942c40008cbc889) (lf 0x7fe5828daffcb044e51f5ce27f84028502e))
        (nd (lf 0xffcb08228875ce2460f021057e) (lf 0x6edcecde8ec210594)))
    let t41 : NatTree :=
      nd
       (nd
        (nd (lf 0xffcb086ccf49084f6814398533) (lf 0x42a4213ae4c4a173bc63942e988382109e2))
        (nd (lf 0x45450bc1a640a1746c530c4817002c385d9) (lf 0x376e713fc520c481703a285d1b)))
       (nd
        (nd (lf 0x42ca15304629ca4ae81b28543d) (lf 0x834a176345d1ca430019109843))
        (nd (lf 0x7fe5820128c8e523e4281ca44b80d49d4d0) (lf 0x851ca47c83a2854c1)))
    let t42 : NatTree :=
      nd
       (nd
        (nd (lf 0x1e04208be63021532c008610380010c1009) (lf 0x1ff960c36a2b285d75))
        (nd (lf 0x8cbc426) (lf 0x11f94290a9bf21045f)))
       (nd
        (nd (lf 0x2b6944de) (lf 0xffcb041ad16dcea97130a9d51d))
        (nd (lf 0x8442106c5ac2141101fd4e80d85c0854eb) (lf 0xc6d4ea8e916b9d52e)))
    let t43 : NatTree :=
      nd
       (nd
        (nd (lf 0x25ed2937626c84215815b4a4dd8010c1c6f) (lf 0x7fe5821dc0043041a400860e9a8010c1c59))
        (nd (lf 0x1ff960f068010c1c22) (lf 0x5ac2143e8409ca25e8041450f6)))
       (nd
        (nd (lf 0x27b738ad4376e715a8b5842a65802c3847d) (lf 0x2264210c03ec8421800465e4ad8010c1483))
        (nd (lf 0x3b44210c0636a74418bad4e8830ee39443a) (lf 0)))
    let t44 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe5850126888423500161c2e4002c384c0) (lf 0x2221a97000b0e140815b4a5048010c14aa))
        (nd (lf 0x5870b4e20484250800860abd915210942) (lf 0x14450b922010515168079084f9176b9d86d)))
       (nd
        (nd (lf 0x161c2408010c1da9) (lf 0x2067290f61546281c4035d2aa18010c1d0f))
        (nd (lf 0x7fe58394affc714170035d2a180041451ee) (lf 0x9839487b)))
    let t45 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe58242a60821568c9c1082cc804109c07) (lf 0x587083c424841690781082278ae210465))
        (nd (lf 0x1de10ab4643ae7640c079082278010c1122) (lf 0x1da50b08610ca16214881082430010c1088)))
       (nd
        (nd (lf 0x3c1738b944e6e761b516dce302002c3897c) (lf 0x45250c0e2646e761b44694309088d286071))
        (nd (lf 0x14a50b96601ae9437d221430389b1210572) (lf 0x21831da676e766e46edce2c40aa286121)))
    let t46 : NatTree :=
      nd
       (nd
        (nd (lf 0x26c31294c3186254c81b1ca2d2002c39ca4) (lf 0x3ff2c1da9))
        (nd (lf 0x1fb9c849) (lf 0x3cb738acc754e5169056884a4003fa9d852)))
       (nd
        (nd (lf 0x4bda5256c8e5ce6c58fcb9cd8b) (lf 0x24ed292b6ffcb0532c0465e4c09611895cf))
        (nd (lf 0x21d73a11a3b4a167140465e48e00414588f) (lf 0)))
    let t47 : NatTree :=
      nd
       (nd
        (nd (lf 0x12773a9a083c6246a81fd4ea18002c3854f) (lf 0x5846246a8020a2ea58010c2809))
        (nd (lf 0x2c231228e472e75080c59084d7080b9d420) (lf 0x25ed28a4a58ce512a415b4a292bff58957f)))
       (nd
        (nd (lf 0x7fe5821104f6e72668409ca254808cbc4ba) (lf 0x4647293e458ce5284c0465e2aa008cbc528))
        (nd (lf 0x6450a276484a154508a9ca4a1081394942) (lf 0x11978a6658ce525080465e22b804145420)))
    let t48 : NatTree :=
      nd
       (nd
        (nd (lf 0x776e7546400860837093b9d587) (lf 0x1ffac4abd8812104bd))
        (nd (lf 0) (lf 0x4d86241ad24942e8b80728582d)))
       (nd
        (nd (lf 0x1483120d60352751f8d0842a14009085428) (lf 0x819ca2278ed2855d6))
        (nd (lf 0x1503120d60232f14900465e2240f6b9d4d0) (lf 0xffcb04160875ce6808010c2071)))
    let t49 : NatTree :=
      nd
       (nd
        (nd (lf 0x2d610a8daffcb054508d5ce870909210809) (lf 0x7fe582a54ffcb052980465e4da008cbc95c))
        (nd (lf 0xf3108404808cbc8f9) (lf 0)))
       (nd
        (nd (lf 0x20d28513b) (lf 0x7fe38a9c80e8a1446806a4e8cb802c39ccc))
        (nd (lf 0x2c6728c1c31ca144c0409ca282804145094) (lf 0x7fe38a0d6600a144ec191430e700908602b)))
    let t50 : NatTree :=
      nd
       (nd
        (nd (lf 0x1503131960043074b02a8c4e231520851d5) (lf 0x8650a8a80d8e522e49b0c4c659623948b9))
        (nd (lf 0x7fe5840e281c8426fcea9ca404803bc9197) (lf 0xa231388c5ac2144ed069430a98a1189c46)))
       (nd
        (nd (lf 0x1bb739b38050e612ec00860a9520a285cae) (lf 0xc050b95c834a173ec0790847c8010c1514))
        (nd (lf 0x21050b9f630c6271184090847e1f7285cae) (lf 0x5870a804e6e736700161c2bb802c38427)))
    let t51 : NatTree :=
      nd
       (nd
        (nd (lf 0xb0e281c0161c4c18010c1957) (lf 0xffd6263dc08886c7b8010c19c5))
        (nd (lf 0x49c50b1967b0a1743cf39ca4da09e28608e) (lf 0x3ec50b1960c8a1854c191428c7843285032)))
       (nd
        (nd (lf 0x78ae73670c59082c5032285d0f) (lf 0xdf90824c00f210498))
        (nd (lf 0x3444209305f42155ccbb5ce6ce0010c1058) (lf 0x2221a0f80043086c40086084d120189c46)))
    let t52 : NatTree :=
      nd
       (nd
        (nd (lf 0x488e514442a8c4ea58010c11d4) (lf 0x1210b8308488417f8df9082e3993189d4b))
        (nd (lf 0xffcb0530407908254803bc94d0) (lf 0x10edceae28010c1145)))
       (nd
        (nd (lf 0x7fe583a36ffcb073bc581ca24f09821050c) (lf 0x7fe38a05cffcb074c45114284809e28548b))
        (nd (lf 0x3cc420abe035274568020a3090804146071) (lf 0x10242095211ce510e80fdcec3d00d49d068)))
    let t53 : NatTree :=
      nd
       (nd
        (nd (lf 0x3d67290e46cce521c8781082549033949d2) (lf 0xffcb044890b0c4d02808cbc479))
        (nd (lf 0x7fe5842a6ffc715140101ca439008cbc442) (lf 0x7fe38a924488e525380465e242008cbc42c)))
       (nd
        (nd (lf 0x41a50ba2e0c8a176400161c306002c385e0) (lf 0x123285d17))
        (nd (lf 0x6450ba2e050e618000a1cc292006b9d416) (lf 0x600a1745c02084803002c38601)))
    let t54 : NatTree :=
      nd
       (nd
        (nd (lf 0xd99ca501802c388f9) (lf 0x8a8a1520d09b4a4dd9862109bb))
        (nd (lf 0x56d28bf007ee710a40161c4820010c1880) (lf 0xffcb0770cf40848c98ab2108e5)))
       (nd
        (nd (lf 0x1ed73a1860f48410e80a908207003bc95ea) (lf 0xfb21043a))
        (nd (lf 0x101739b160232f1768020a2afd8041455cf) (lf 0x21829ac0232f1660008610a98010c20cf)))
    let t55 : NatTree :=
      nd
       (nd
        (nd (lf 0x10edce8d105d2108f5) (lf 0x1f973a2d6202e745ac0161c287002c384b6))
        (nd (lf 0x8c42112673ee745acc6d4e8869f6285c2f) (lf 0x8050b85e4f6e745ac00860a608010c143d)))
       (nd
        (nd (lf 0x10c1d31) (lf 0x49250a90602421405c00860e8d8010c1cef))
        (nd (lf 0x57942a6b003bc9068) (lf 0x8a4a146ac020a28dc003bc915a)))
    let t56 : NatTree :=
      nd
       (nd
        (nd (lf 0x1017393ca00ef2430c008608108010c1d13) (lf 0x28730bb46082145e85884286a8010c1ca5))
        (nd (lf 0xb0e1054c6d4ecc00010c1dfa) (lf 0x778428bd0010c1d34)))
       (nd
        (nd (lf 0x5808426fc86908482087285c8a) (lf 0x5ac21520c0161c2258010c1527))
        (nd (lf 0x1f973a3a26c48426fc0161c24c002c3846c) (lf 0x3447289300e8a172280161c2c5002c38482)))
    let t57 : NatTree :=
      nd
       (nd
        (nd (lf 0xada5176800860c890010c1862) (lf 0x9004248280161c4c1002c388fc))
        (nd (lf 0xffcb0743c0d9428108010c186d) (lf 0x10edce8ef01439891c)))
       (nd
        (nd (lf 0) (lf 0x2183b863f2e7508077842a658010c10fa))
        (nd (lf 0x3c42108207884109c0465e2f98010c106b) (lf 0x33e420a1c7348414903f9082870010c216c)))
    let t58 : NatTree :=
      nd
       (nd
        (nd (lf 0xa321050e) (lf 0x1863140e076ca173090b942a3696118983b))
        (nd (lf 0x10c5ce806880b9d00d) (lf 0x1a9391400232f25380465e43900414583b)))
       (nd
        (nd (lf 0x11978bf08ec4251888e5cec1d880b9d83b) (lf 0x3ee50a24442ca171bc6edce2b680414502e))
        (nd (lf 0x22d73b2c82ed2742b41914289100d49d0c3) (lf 0x14a50a8da202e7627c508c503800d49d0ad)))
    let t59 : NatTree :=
      nd
       (nd
        (nd (lf 0x41a50a9960ada512ec27dcec4f8ed28557b) (lf 0x2a410a850584626694a808489e008cbc43a))
        (nd (lf 0x101739bea430a1730819142a65804145450) (lf 0x30050a9963f2e715b41d142e37804145492)))
       (nd
        (nd (lf 0x47d73a8a00105141e0bb5cea28032285da9) (lf 0x13f73a90e03c842508405cea280143985f8))
        (nd (lf 0x43173a8320043051b493108287080b9d419) (lf 0x58713da13ee751980c88480a004145c47)))
    let t60 : NatTree :=
      nd
       (nd
        (nd (lf 0x19573aa4e0ada5180015b4a292016b9c410) (lf 0xa80848b7802c3881a))
        (nd (lf 0x2182bba6144244b4758848b7802c38893) (lf 0x2c38825)))
       (nd
        (nd (lf 0x33210a8da44c8410f077842a41808cbc60e) (lf 0x1de10a8da11421520c81108216008cbc4c4))
        (nd (lf 0x7fe58231e5482151b40465e288804145532) (lf 0x33b738ac228c8410b03f9082160010c208a)))
    let t61 : NatTree :=
      nd
       (nd
        (nd (lf 0x47d73a2a45dae745486edce8c4893b9d0c3) (lf 0x132421178202e745488a5ce867080b9d0ce))
        (nd (lf 0x3c173a39600ef222800161c21d002c3840e) (lf 0x33650c360646e745480465e46a0010c1450)))
       (nd
        (nd (lf 0x7feb130864bda5257015b4a4ae016b9c81c) (lf 0x3ff2c1cfb))
        (nd (lf 0x382105c8) (lf 0x56d291f203527479c020a28a380414506b)))
    let t62 : NatTree :=
      nd
       (nd
        (nd (lf 0x24650a90631ca1520ccc942a3684d28546d) (lf 0x3b650a8da3186265a001de48f38010c1ddf))
        (nd (lf 0x7fe582260444e523f884142a4183228546d) (lf 0x42850a8da5c0a151b4b2142a3690b285088)))
       (nd
        (nd (lf 0x42442140e650a176352610850a002c385c7) (lf 0xe450ba6a1c8a176340465e2c88c4285c6f))
        (nd (lf 0x11a50ba6a1c8a1755829942e37802c385fe) (lf 0xcd942ec6977285d35)))
    let t63 : NatTree :=
      nd
       (nd
        (nd (lf 0x26450a012428e512ec39142804814398a09) (lf 0x32850a012430a14024259ca2211e810943b))
        (nd (lf 0x33650a01243ce52400501ca242013285009) (lf 0x30a2128763b8e510b03d1ca21605b394479)))
       (nd
        (nd (lf 0x7fe583a26ffcb051400086088b0010c10ea) (lf 0x7feb12114618841660bf1082a001110d08a))
        (nd (lf 0xe81082bb808cbc809) (lf 0x700a172b8088868a28010c118f)))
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

private def cosmoCert6Bad2 : Bucket4Set where
  depth := 6
  isEmpty := false
  entryBits := 20
  entryMask := 0xfffff
  c1 := 353895831
  c2 := 1183089463
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd (nd (lf 0x3c8f9) (lf 0x41da8)) (nd (lf 0x388d438465) (lf 0x3889c385c23847d3845d)))
       (nd (nd (lf 0x39ca4385a43845f3844f) (lf 0x39ccc385dc)) (nd (lf 0x41514410953844b) (lf 0)))
    let t1 : NatTree :=
      nd
       (nd (nd (lf 0x38893) (lf 0x3c8fc3c4bd38a103843c)) (nd (lf 0) (lf 0x414c13c4a9)))
       (nd
        (nd (lf 0x411e93c4bb388b93843a) (lf 0x3c942385c738482))
        (nd (lf 0x4121538486) (lf 0x41088)))
    let t2 : NatTree :=
      nd
       (nd (nd (lf 0x38509) (lf 0x41cb3)) (nd (lf 0x38505) (lf 0)))
       (nd (nd (lf 0x4113939c0f388093852f) (lf 0x41141)) (nd (lf 0) (lf 0x41ca54113d3c55438942)))
    let t3 : NatTree :=
      nd
       (nd
        (nd (lf 0x410093c9b43c87f38983) (lf 0x41cae3c5ad3850c))
        (nd (lf 0x410963c87b3c591) (lf 0x4502e41d1b)))
       (nd (nd (lf 0) (lf 0x3c9f23c9d2)) (nd (lf 0x38965) (lf 0x411783850e)))
    let t4 : NatTree :=
      nd
       (nd
        (nd (lf 0x4586d410d338918384a9) (lf 0x38616))
        (nd (lf 0x38904) (lf 0x41c2f4146d388fc384bd)))
       (nd (nd (lf 0x4280939cd2) (lf 0x384c7)) (nd (lf 0x454503c50c384db) (lf 0x410b7)))
    let t5 : NatTree :=
      nd
       (nd (nd (lf 0x3c505) (lf 0x38601)) (nd (lf 0x41c6f) (lf 0x41ddf41c8a4112238498)))
       (nd (nd (lf 0x410f4384ca) (lf 0)) (nd (lf 0x411db3c986388e53860b) (lf 0x410d8)))
    let t6 : NatTree :=
      nd
       (nd
        (nd (lf 0x4106e3c8d43859938434) (lf 0x3c89c3887b385513842c))
        (nd (lf 0x3887f) (lf 0x389bc388773859d38408)))
       (nd (nd (lf 0x454e4410443c5e03855f) (lf 0x3884138577)) (nd (lf 0x38825) (lf 0x3c45f3c44f)))
    let t7 : NatTree :=
      nd
       (nd
        (nd (lf 0x410693885e3859438584) (lf 0x3c8a73c49838856))
        (nd (lf 0x3c46c389bf) (lf 0x38423)))
       (nd (nd (lf 0x3c8e53c48638415) (lf 0x450a841d0f)) (nd (lf 0x414aa3c5c738860) (lf 0x3857e)))
    nd (nd (nd t0 t1) (nd t2 t3)) (nd (nd t4 t5) (nd t6 t7))

private def cosmoCert_6 : CosmoStepCert where
  p0 := cosmoCert6P0
  p1 := cosmoCert6P1
  bad2 := cosmoCert6Bad2

private theorem cosmoCert_6_init :
    cosmoCert_6.p0.contains (packCosmo0 0 0 0) = true := rfl

private theorem cosmoCert_6_p0_c0 :
    checkRange (cosmoCert_6.p0.checkBucket (checkP0Entry cosmoDFA_5 cosmoDFA_6 cosmoCert_6))
      512 6 0 = true := rfl
private theorem cosmoCert_6_p0_c1 :
    checkRange (cosmoCert_6.p0.checkBucket (checkP0Entry cosmoDFA_5 cosmoDFA_6 cosmoCert_6))
      512 6 64 = true := rfl
private theorem cosmoCert_6_p0_c2 :
    checkRange (cosmoCert_6.p0.checkBucket (checkP0Entry cosmoDFA_5 cosmoDFA_6 cosmoCert_6))
      512 6 128 = true := rfl
private theorem cosmoCert_6_p0_c3 :
    checkRange (cosmoCert_6.p0.checkBucket (checkP0Entry cosmoDFA_5 cosmoDFA_6 cosmoCert_6))
      512 6 192 = true := rfl
private theorem cosmoCert_6_p0_c4 :
    checkRange (cosmoCert_6.p0.checkBucket (checkP0Entry cosmoDFA_5 cosmoDFA_6 cosmoCert_6))
      512 6 256 = true := rfl
private theorem cosmoCert_6_p0_c5 :
    checkRange (cosmoCert_6.p0.checkBucket (checkP0Entry cosmoDFA_5 cosmoDFA_6 cosmoCert_6))
      512 6 320 = true := rfl
private theorem cosmoCert_6_p0_c6 :
    checkRange (cosmoCert_6.p0.checkBucket (checkP0Entry cosmoDFA_5 cosmoDFA_6 cosmoCert_6))
      512 6 384 = true := rfl
private theorem cosmoCert_6_p0_c7 :
    checkRange (cosmoCert_6.p0.checkBucket (checkP0Entry cosmoDFA_5 cosmoDFA_6 cosmoCert_6))
      512 6 448 = true := rfl
private theorem cosmoCert_6_p0 :
    cosmoCert_6.p0.checkAll (checkP0Entry cosmoDFA_5 cosmoDFA_6 cosmoCert_6) = true := by
  apply Bucket4Set.checkAll_of_checkRange
  have h_0_0 := checkRange_of_halves cosmoCert_6_p0_c0 cosmoCert_6_p0_c1
  have h_0_1 := checkRange_of_halves cosmoCert_6_p0_c2 cosmoCert_6_p0_c3
  have h_0_2 := checkRange_of_halves cosmoCert_6_p0_c4 cosmoCert_6_p0_c5
  have h_0_3 := checkRange_of_halves cosmoCert_6_p0_c6 cosmoCert_6_p0_c7
  have h_1_0 := checkRange_of_halves h_0_0 h_0_1
  have h_1_1 := checkRange_of_halves h_0_2 h_0_3
  exact checkRange_of_halves h_1_0 h_1_1

private theorem cosmoCert_6_p1_c0 :
    checkRange (cosmoCert_6.p1.checkBucket (checkP1Entry cosmoDFA_5 cosmoDFA_6 cosmoCert_6))
      512 6 0 = true := rfl
private theorem cosmoCert_6_p1_c1 :
    checkRange (cosmoCert_6.p1.checkBucket (checkP1Entry cosmoDFA_5 cosmoDFA_6 cosmoCert_6))
      512 6 64 = true := rfl
private theorem cosmoCert_6_p1_c2 :
    checkRange (cosmoCert_6.p1.checkBucket (checkP1Entry cosmoDFA_5 cosmoDFA_6 cosmoCert_6))
      512 6 128 = true := rfl
private theorem cosmoCert_6_p1_c3 :
    checkRange (cosmoCert_6.p1.checkBucket (checkP1Entry cosmoDFA_5 cosmoDFA_6 cosmoCert_6))
      512 6 192 = true := rfl
private theorem cosmoCert_6_p1_c4 :
    checkRange (cosmoCert_6.p1.checkBucket (checkP1Entry cosmoDFA_5 cosmoDFA_6 cosmoCert_6))
      512 6 256 = true := rfl
private theorem cosmoCert_6_p1_c5 :
    checkRange (cosmoCert_6.p1.checkBucket (checkP1Entry cosmoDFA_5 cosmoDFA_6 cosmoCert_6))
      512 6 320 = true := rfl
private theorem cosmoCert_6_p1_c6 :
    checkRange (cosmoCert_6.p1.checkBucket (checkP1Entry cosmoDFA_5 cosmoDFA_6 cosmoCert_6))
      512 6 384 = true := rfl
private theorem cosmoCert_6_p1_c7 :
    checkRange (cosmoCert_6.p1.checkBucket (checkP1Entry cosmoDFA_5 cosmoDFA_6 cosmoCert_6))
      512 6 448 = true := rfl
private theorem cosmoCert_6_p1 :
    cosmoCert_6.p1.checkAll (checkP1Entry cosmoDFA_5 cosmoDFA_6 cosmoCert_6) = true := by
  apply Bucket4Set.checkAll_of_checkRange
  have h_0_0 := checkRange_of_halves cosmoCert_6_p1_c0 cosmoCert_6_p1_c1
  have h_0_1 := checkRange_of_halves cosmoCert_6_p1_c2 cosmoCert_6_p1_c3
  have h_0_2 := checkRange_of_halves cosmoCert_6_p1_c4 cosmoCert_6_p1_c5
  have h_0_3 := checkRange_of_halves cosmoCert_6_p1_c6 cosmoCert_6_p1_c7
  have h_1_0 := checkRange_of_halves h_0_0 h_0_1
  have h_1_1 := checkRange_of_halves h_0_2 h_0_3
  exact checkRange_of_halves h_1_0 h_1_1

private theorem cosmoCert_6_p2 :
    cosmoCert_6.bad2.checkAll (checkP2Entry cosmoDFA_5 cosmoCert_6) = true := rfl

private theorem cosmoCert_6_check :
    cosmoCert_6.check cosmoDFA_5 cosmoDFA_6 = true :=
  CosmoStepCert.check_of_parts cosmoCert_6_init cosmoCert_6_p0
    cosmoCert_6_p1 cosmoCert_6_p2

/-- Day-6 inclusion step: every atomic factor of `audioactive u` for
`u ∈ cosmoDFA_5` (`u ∈ DayOne`) is accepted by `cosmoDFA_6`. -/
theorem cosmoStep_6_sound (u v : List Sym)
    (hu : cosmoDFA_5.acceptsNat (u.map fun a ↦ a.toFin.val) = true)
    (hu_day : u ∈ DayOne) (hv : IsAtomicFactor v (audioactive u)) :
    cosmoDFA_6.acceptsNat (v.map fun a ↦ a.toFin.val) = true :=
  CosmoStepCert.sound cosmoDFA_5 cosmoDFA_6 cosmoCert_6 cosmoCert_6_check
    rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    u v hu hu_day hv

end

end Papers.arxiv_2409_20341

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
# Cosmological Step Certificates (Day 9)

Kernel-verified `CosmoStepCert` inclusion proofs for Day 9
of Section 3.3 of `arXiv:2409.20341`.

## Main results

- `cosmoStep_9_sound`: atomic factors of `audioactive u` for `u ∈ D_8` lie in `D_9`.
-/

namespace Papers.arxiv_2409_20341

public section

private abbrev nd := NatTree.node
private abbrev lf := NatTree.leaf
private def cosmoCert9P0 : Bucket4Set where
  depth := 9
  isEmpty := false
  entryBits := 20
  entryMask := 0xfffff
  c1 := 926036945
  c2 := 1416944393
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd
        (nd (lf 0x4584741dbc14595) (lf 0x385c51d0b81043a05d6c))
        (nd (lf 0x41d89) (lf 0x41def41450148fd10808)))
       (nd
        (nd (lf 0x4106638411) (lf 0x41c081d5d4))
        (nd (lf 0x1d93c1cc681850905c51) (lf 0x4518e39d20)))
    let t1 : NatTree :=
      nd
       (nd
        (nd (lf 0x41caf3851e1d4121c409) (lf 0x41d151c80f0948105c5f))
        (nd (lf 0) (lf 0x1c43c14587144bb)))
       (nd
        (nd (lf 0x3c4c51c8591057a051d8) (lf 0x148c61849510514))
        (nd (lf 0x3c55e) (lf 0x3c4f8389a1)))
    let t2 : NatTree :=
      nd
       (nd (nd (lf 0x1c8f9) (lf 0x3c5cb09971)) (nd (lf 0x2544f251e614473) (lf 0x418ff055e0)))
       (nd
        (nd (lf 0x189eb05d32) (lf 0x455a4420b71d419050c4))
        (nd (lf 0x3888d1c50f09455050f7) (lf 0)))
    let t3 : NatTree :=
      nd
       (nd
        (nd (lf 0x48803389cd) (lf 0x495e81d45a1d125095fb))
        (nd (lf 0x14904108db105a609562) (lf 0x10540)))
       (nd (nd (lf 0x41cdb3c8a81d03d) (lf 0x5c8b)) (nd (lf 0x1d00a) (lf 0x495593c8db)))
    let t4 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x3c442149ed14921105c3)) (nd (lf 0x1052a) (lf 0x1c53a05df6)))
       (nd
        (nd (lf 0x41c5f3c5c338803109ad) (lf 0x495dc185931489f05cdb))
        (nd (lf 0x38567) (lf 0x3883610442)))
    let t5 : NatTree :=
      nd
       (nd
        (nd (lf 0x41d6c095a4094d8060b7) (lf 0x1c460189d5))
        (nd (lf 0x1081e051470507b) (lf 0x4904c389433887714578)))
       (nd (nd (lf 0x58ff) (lf 0)) (nd (lf 0x3c54f) (lf 0x41c513c81e)))
    let t6 : NatTree :=
      nd
       (nd (nd (lf 0x1d5be05c08) (lf 0x384c7104080915b05066)) (nd (lf 0x41c8b1d98c) (lf 0x3c8be)))
       (nd
        (nd (lf 0x3c4d43c40805def05450) (lf 0x5d89))
        (nd (lf 0x1d83e149800984705dbc) (lf 0x6157)))
    let t7 : NatTree :=
      nd
       (nd (nd (lf 0x384201ccaa1c975090b4) (lf 0)) (nd (lf 0x108cc) (lf 0x494fb3c47c105fd)))
       (nd
        (nd (lf 0x410c41c4f211c8c) (lf 0x41d32250150a0a6))
        (nd (lf 0x5caf) (lf 0x1d0610946b0913605d15)))
    let t8 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x3c5e4)) (nd (lf 0x3c9211d0151c40d05cc9) (lf 0x415e3)))
       (nd (nd (lf 0x104e5) (lf 0x420d01c4f5050dd)) (nd (lf 0x149a8) (lf 0x1c58e1c4c2)))
    let t9 : NatTree :=
      nd
       (nd (nd (lf 0x9010) (lf 0x9c7e)) (nd (lf 0x149e9) (lf 0x4542e061c0)))
       (nd (nd (lf 0x420293c98d) (lf 0x3c9f3145330a19a)) (nd (lf 0x3886518990) (lf 0x3859605069)))
    let t10 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x3899e)) (nd (lf 0x10511104450919805d77) (lf 0x420fc1d45e)))
       (nd
        (nd (lf 0x1441f) (lf 0x1d00e099b609017))
        (nd (lf 0x1d04110961) (lf 0x41c793c5dd1d8ae0d4da)))
    let t11 : NatTree :=
      nd
       (nd (nd (lf 0x385c2) (lf 0x41ced)) (nd (lf 0x185ee) (lf 0x1d0e81046a)))
       (nd
        (nd (lf 0x1497c095da) (lf 0x98a9))
        (nd (lf 0x41027259f1149490557e) (lf 0x250b81441110585)))
    let t12 : NatTree :=
      nd
       (nd
        (nd (lf 0x495d4144b005ced) (lf 0x41069385ac10421))
        (nd (lf 0x4619a3c93d10454) (lf 0x1d138148e4144e309141)))
       (nd
        (nd (lf 0x45c7e108d7105a2) (lf 0x1093d10871))
        (nd (lf 0x421c01c91a00805) (lf 0x589d05568)))
    let t13 : NatTree :=
      nd
       (nd (nd (lf 0x494e1) (lf 0x3c594)) (nd (lf 0x5c79) (lf 0x41cc91094b)))
       (nd (nd (lf 0x60fc) (lf 0x1847c)) (nd (lf 0x1d4e114958095b6) (lf 0)))
    let t14 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c480060d0) (lf 0x1d54e))
        (nd (lf 0x458a93c5190609d05160) (lf 0x1d44f1d1e614992)))
       (nd
        (nd (lf 0x45481388a7144dc055e3) (lf 0xd833050ab))
        (nd (lf 0) (lf 0x384d914844109b80916d)))
    let t15 : NatTree :=
      nd
       (nd
        (nd (lf 0x1d559) (lf 0x459010602905421))
        (nd (lf 0x3c9aa1d4741c53705053) (lf 0x41d77105271045b)))
       (nd (nd (lf 0x459b6410ab) (lf 0x1d55c)) (nd (lf 0) (lf 0x4853738498)))
    let t16 : NatTree :=
      nd
       (nd (nd (lf 0x421570542e) (lf 0x250341452a)) (nd (lf 0x385271d0e6) (lf 0x42053145c3)))
       (nd (nd (lf 0x3c83614442) (lf 0x1d5031c5c610550)) (nd (lf 0x450573c8031c5f9) (lf 0)))
    let t17 : NatTree :=
      nd
       (nd (nd (lf 0x495c13851918578) (lf 0x1481e10992061f8)) (nd (lf 0x3c844) (lf 0)))
       (nd (nd (lf 0x1c51f06110) (lf 0)) (nd (lf 0x1d4291087709833) (lf 0x3899c1c486)))
    let t18 : NatTree :=
      nd
       (nd (nd (lf 0x491123893d0a1d905daf) (lf 0x41dff05476)) (nd (lf 0) (lf 0x3c4c738970)))
       (nd (nd (lf 0x41d173c8e4) (lf 0x3c94a1ccde18980)) (nd (lf 0x410f70911b) (lf 0x3c5e2109cc)))
    let t19 : NatTree :=
      nd
       (nd (nd (lf 0x490d11d186) (lf 0x420f3104a2)) (nd (lf 0x1d1531d087) (lf 0x148990982c)))
       (nd
        (nd (lf 0x3c8a3) (lf 0x41c70384df25425))
        (nd (lf 0x1447c105f00618b) (lf 0x415d31d872410351058a)))
    let t20 : NatTree :=
      nd
       (nd (nd (lf 0x3894c060f3) (lf 0x145e7)) (nd (lf 0x1c4cf) (lf 0x421104189d3c9a8)))
       (nd (nd (lf 0x421f805c70) (lf 0x41dbb1c8ec)) (nd (lf 0x3c8c0055d3) (lf 0)))
    let t21 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x4142e189040d56205d17))
        (nd (lf 0x3c9cd1d09610418) (lf 0x1d030148a80d5fb0d1fa)))
       (nd (nd (lf 0x14990) (lf 0)) (nd (lf 0) (lf 0x1059905dff0552c)))
    let t22 : NatTree :=
      nd
       (nd
        (nd (lf 0x4218b3845c18587) (lf 0x109a10613b))
        (nd (lf 0x39d05) (lf 0x3c5841d5ec0d48109057)))
       (nd
        (nd (lf 0x4908106053) (lf 0x3884638511094da))
        (nd (lf 0x4582c1cdce1c42f1457a) (lf 0x1041f)))
    let t23 : NatTree :=
      nd
       (nd
        (nd (lf 0x4555141476145ee105c5) (lf 0x461d941daf1089410846))
        (nd (lf 0x3c411189e5) (lf 0x2512b)))
       (nd (nd (lf 0x3846a) (lf 0x42062254e210411)) (nd (lf 0x39ddf1446d) (lf 0x188fd148081097c)))
    let t24 : NatTree :=
      nd
       (nd (nd (lf 0x384840d141) (lf 0x1d57b108fd)) (nd (lf 0) (lf 0x144210585d)))
       (nd
        (nd (lf 0x41d303c42b14509) (lf 0x458211047a))
        (nd (lf 0x388a11d12b054400503f) (lf 0x389071493d)))
    let t25 : NatTree :=
      nd
       (nd (nd (lf 0x10856) (lf 0x41dd710587)) (nd (lf 0x49076104ee) (lf 0x4911d1d43b1d1d2)))
       (nd (nd (lf 0x3c5873855e1d051) (lf 0x1d0b7)) (nd (lf 0x258721d8f11449505cd2) (lf 0x3c8ef)))
    let t26 : NatTree :=
      nd
       (nd (nd (lf 0x1449c) (lf 0x41dc941d29)) (nd (lf 0) (lf 0x5d0c)))
       (nd
        (nd (lf 0x411d6410dd108c3) (lf 0x3844a105280618f058bc))
        (nd (lf 0x1d50e184dc10890060f6) (lf 0x4851c149eb1082a)))
    let t27 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x1d5e8)) (nd (lf 0) (lf 0x1d01709421)))
       (nd (nd (lf 0x48442) (lf 0x3c432388db385a61d49a)) (nd (lf 0x4901741d6a1044e) (lf 0x1d04c)))
    let t28 : NatTree :=
      nd
       (nd (nd (lf 0x41cd23c89f1d034) (lf 0)) (nd (lf 0x3844214478) (lf 0x1c600)))
       (nd (nd (lf 0) (lf 0x389f71c816)) (nd (lf 0x1459301408) (lf 0x3c9ed385c305d6a)))
    let t29 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x6113051d6))
        (nd (lf 0x494a94185d1c555149d5) (lf 0x384671496f09c37051a3)))
       (nd (nd (lf 0) (lf 0x3881e18949)) (nd (lf 0) (lf 0x414401d0750d8a905d29)))
    let t30 : NatTree :=
      nd
       (nd (nd (lf 0x1d1ae1d4171086509821) (lf 0x5d30)) (nd (lf 0x14526) (lf 0x3c98005dc9)))
       (nd
        (nd (lf 0x584705512) (lf 0x491ae))
        (nd (lf 0x491e141ccb3c5633846e) (lf 0x384d4384081d89a)))
    let t31 : NatTree :=
      nd
       (nd (nd (lf 0x1484d) (lf 0x3887d1c9d1189a806024)) (nd (lf 0x41d0c) (lf 0x41d721d008109f4)))
       (nd
        (nd (lf 0x4218f418bc389fe1d4f1) (lf 0x1d156))
        (nd (lf 0x3842d1c581) (lf 0x4946f45c371499b05dd7)))
    let t32 : NatTree :=
      nd
       (nd
        (nd (lf 0x49135485f9108a1) (lf 0x484c710907))
        (nd (lf 0x484fa3845b14491061a0) (lf 0x4949d39c0c091231442b)))
       (nd
        (nd (lf 0x4213b1d49d) (lf 0x1c4fa1048405cea))
        (nd (lf 0x385761d1350d96905115) (lf 0x1c4c70d903091a4)))
    let t33 : NatTree :=
      nd
       (nd
        (nd (lf 0x49429) (lf 0x484863c4dc148ef108c6))
        (nd (lf 0x389b8) (lf 0x4851f38871389521055e)))
       (nd (nd (lf 0x3c8c63849c0a13905c43) (lf 0)) (nd (lf 0x3c89305008) (lf 0)))
    let t34 : NatTree :=
      nd
       (nd
        (nd (lf 0x384ac2554e148a7091d0) (lf 0x388d7385a2))
        (nd (lf 0x1d0c81044a) (lf 0x41d0025982104b0)))
       (nd (nd (lf 0x4506c3c4e3) (lf 0x38454)) (nd (lf 0x3c4b01d5180d144) (lf 0x38421)))
    let t35 : NatTree :=
      nd
       (nd (nd (lf 0x450ad3c524) (lf 0x99fc)) (nd (lf 0x14432) (lf 0x41cbf3c9581d8f4)))
       (nd (nd (lf 0x41da73894b051b5) (lf 0x9579)) (nd (lf 0x1c803) (lf 0x49087388b2)))
    let t36 : NatTree :=
      nd
       (nd
        (nd (lf 0x410083c5743847f1d5dc) (lf 0x384e5090ad))
        (nd (lf 0x109f7090e005cbf) (lf 0x4613941c43185dd)))
       (nd (nd (lf 0) (lf 0x1d8291d1bf1c5b705da7)) (nd (lf 0x1499e05106) (lf 0x389021d4c1)))
    let t37 : NatTree :=
      nd
       (nd (nd (lf 0x3c53309006) (lf 0x3c4730906c)) (nd (lf 0) (lf 0x421a009039)))
       (nd (nd (lf 0x1d11841cea05d0001003) (lf 0x3c9e9)) (nd (lf 0x1046705ccd) (lf 0x411150d97f)))
    let t38 : NatTree :=
      nd
       (nd
        (nd (lf 0x145631046e) (lf 0x3c41f189f3104d4))
        (nd (lf 0x918e) (lf 0x411b5389610040200001)))
       (nd (nd (lf 0x1d53c1c934) (lf 0x384451cc03)) (nd (lf 0x1d90a) (lf 0x109bd)))
    let t39 : NatTree :=
      nd
       (nd (nd (lf 0x1042d) (lf 0x3c97c01c04)) (nd (lf 0x38585185e4) (lf 0x3c9491d9b1109fe1d403)))
       (nd (nd (lf 0x1d4fb1087d) (lf 0)) (nd (lf 0x1d4c809c07) (lf 0)))
    let t40 : NatTree :=
      nd
       (nd
        (nd (lf 0x41db2148c006031) (lf 0x3c9e50548f0508e))
        (nd (lf 0x1d4e21052f) (lf 0x418474151209551)))
       (nd
        (nd (lf 0x4957b41c643c8fd38808) (lf 0x1094c05c14))
        (nd (lf 0x3c595185cb) (lf 0x41c973843a)))
    let t41 : NatTree :=
      nd
       (nd (nd (lf 0x41ca538514) (lf 0x3857a)) (nd (lf 0x3c90b1d0a0) (lf 0x104880501a)))
       (nd (nd (lf 0x3c4bb1d8580992d) (lf 0)) (nd (lf 0x491d2) (lf 0x1c8821c54d18524149cd)))
    let t42 : NatTree :=
      nd
       (nd (nd (lf 0x1d82c184c50d12309901) (lf 0x11c1d109ab)) (nd (lf 0) (lf 0x421c8)))
       (nd (nd (lf 0x4211341dde1d074) (lf 0x410a41d0da1045c)) (nd (lf 0x411a314584) (lf 0x11d05)))
    let t43 : NatTree :=
      nd
       (nd (nd (lf 0x11ddf) (lf 0x41db91c848)) (nd (lf 0x41ccd0d0af) (lf 0x385f51d1b4)))
       (nd (nd (lf 0x3854005ce705c1b05013) (lf 0x410633c904)) (nd (lf 0x41c9e) (lf 0xd565)))
    let t44 : NatTree :=
      nd
       (nd (nd (lf 0x2596e184d405db9) (lf 0x490b6389ad145e2)) (nd (lf 0x1d8081494a) (lf 0)))
       (nd
        (nd (lf 0x5063) (lf 0x3852a1c9b3))
        (nd (lf 0x4101a144c710970) (lf 0x2590a2583e1d0b605c9e)))
    let t45 : NatTree :=
      nd
       (nd
        (nd (lf 0x4148f050a4) (lf 0x4907542031104ac05dde))
        (nd (lf 0x1d15d1c489104df0d991) (lf 0x148a3)))
       (nd (nd (lf 0x3c578061c8) (lf 0x941c)) (nd (lf 0) (lf 0x4915d)))
    let t46 : NatTree :=
      nd
       (nd (nd (lf 0x491ca) (lf 0x1099c05c64)) (nd (lf 0x1d98205c97) (lf 0x41ce741c1b0d548)))
       (nd (nd (lf 0x1d131149a9) (lf 0x3890d10519)) (nd (lf 0x1d1ca0d05f0950805db2) (lf 0)))
    let t47 : NatTree :=
      nd
       (nd (nd (lf 0x484b51d573) (lf 0x39c8c)) (nd (lf 0x18442) (lf 0x54ba)))
       (nd
        (nd (lf 0x385fd1d4251d0f00942e) (lf 0x388cc14836))
        (nd (lf 0x1c4b505ca5) (lf 0x420f61cd2214803)))
    let t48 : NatTree :=
      nd
       (nd (nd (lf 0x10567) (lf 0x10902108360d0e00515f)) (nd (lf 0x4157d389f4) (lf 0x10803)))
       (nd (nd (lf 0) (lf 0x1899e145741047f)) (nd (lf 0x451363c99b) (lf 0x4209d)))
    let t49 : NatTree :=
      nd
       (nd (nd (lf 0x1454f) (lf 0x3c9a91c5360954805df2)) (nd (lf 0) (lf 0x414d61c838)))
       (nd (nd (lf 0x4605241c280905f) (lf 0x45d833c526)) (nd (lf 0x1d5c11d02310943) (lf 0x41053)))
    let t50 : NatTree :=
      nd
       (nd (nd (lf 0x1c422) (lf 0)) (nd (lf 0x18563) (lf 0x3c593144d4144080d15b)))
       (nd (nd (lf 0x411db1d145104c706062) (lf 0x3c478)) (nd (lf 0x454d841db01d112148be) (lf 0)))
    let t51 : NatTree :=
      nd
       (nd (nd (lf 0x1c8b309991) (lf 0x45d16)) (nd (lf 0x1d554) (lf 0x54ce)))
       (nd (nd (lf 0x3c96f) (lf 0x454923c9d51d09e10420)) (nd (lf 0x1d0d105cb9) (lf 0x1ca01059ea)))
    let t52 : NatTree :=
      nd
       (nd (nd (lf 0x3847a1088d09d16) (lf 0x3c509)) (nd (lf 0) (lf 0x4505f)))
       (nd (nd (lf 0x41df23c421145cb09492) (lf 0x3852f)) (nd (lf 0x503500c0b) (lf 0x491b4388fd)))
    let t53 : NatTree :=
      nd
       (nd (nd (lf 0x4115f1d4ca) (lf 0x148db108b2051db)) (nd (lf 0) (lf 0x3c4950d9fc05db0)))
       (nd
        (nd (lf 0x3c84d384882556605027) (lf 0x384ee14524109cd))
        (nd (lf 0x38856) (lf 0x3858711c0c0d57909083)))
    let t54 : NatTree :=
      nd
       (nd
        (nd (lf 0x41cb938528148931455e) (lf 0x419ea388c31d081144f8))
        (nd (lf 0x3c9eb3882a) (lf 0x188ef144c51049c38890)))
       (nd
        (nd (lf 0) (lf 0x1d59d1051e090080557d))
        (nd (lf 0x414ce3c49c1c5c710952) (lf 0x39c1d389ab)))
    let t55 : NatTree :=
      nd
       (nd (nd (lf 0x9d83090af) (lf 0xa0520904905c28)) (nd (lf 0x1cd3e) (lf 0x3844e)))
       (nd (nd (lf 0x45971054d6050d5) (lf 0x9565)) (nd (lf 0x11d20) (lf 0x10576)))
    let t56 : NatTree :=
      nd
       (nd (nd (lf 0x38550) (lf 0x4113f0595c)) (nd (lf 0) (lf 0x1d0760605f)))
       (nd (nd (lf 0x105ac09969) (lf 0x251451cc26184c709903)) (nd (lf 0) (lf 0x3c52a)))
    let t57 : NatTree :=
      nd
       (nd (nd (lf 0x41df6188a3) (lf 0)) (nd (lf 0x1d96e) (lf 0x41cd3)))
       (nd
        (nd (lf 0x1d11d14594054fe051c9) (lf 0x4208a05d6b))
        (nd (lf 0x41d88) (lf 0x38992388c61d4850955a)))
    let t58 : NatTree :=
      nd
       (nd (nd (lf 0x5da5) (lf 0x104d905538)) (nd (lf 0x389cc1090d05d72) (lf 0x411ba1c51c108a7)))
       (nd
        (nd (lf 0x4512e384b009144) (lf 0x495be144800d50805cbd))
        (nd (lf 0x45dcf3c8a705cf0) (lf 0x14519)))
    let t59 : NatTree :=
      nd
       (nd
        (nd (lf 0x411461d4b105d64) (lf 0x420e91d44b1c44210498))
        (nd (lf 0x3858a) (lf 0x385f005d9705ccb)))
       (nd (nd (lf 0x428083c8991c9c418803) (lf 0x494b13c9921d566)) (nd (lf 0) (lf 0x384a2149aa)))
    let t60 : NatTree :=
      nd
       (nd (nd (lf 0x60e9) (lf 0x1d49b4555a145dd05146)) (nd (lf 0x41d6b255ec) (lf 0x411c93c99e)))
       (nd (nd (lf 0x4949b1099e) (lf 0x1d8eb06808)) (nd (lf 0) (lf 0x4107b3c5e7)))
    let t61 : NatTree :=
      nd
       (nd (nd (lf 0x4195c) (lf 0x495423c990091fa0912e)) (nd (lf 0x4205f38599) (lf 0x4903d09dcf)))
       (nd
        (nd (lf 0x4945a49125051ba) (lf 0x384181d4a9105c20997f))
        (nd (lf 0x1c59f105f5) (lf 0x1d542)))
    let t62 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x10596)) (nd (lf 0x460a6389bd3841f149f3) (lf 0x488593c57a1d1e11498d)))
       (nd (nd (lf 0) (lf 0x41d64)) (nd (lf 0x4843c41d970d92d) (lf 0x3c4911490b0513f)))
    let t63 : NatTree :=
      nd
       (nd
        (nd (lf 0x41538149e5145e40608a) (lf 0x41da51d1d305dbb))
        (nd (lf 0x3c8083897c1d46f) (lf 0x3c46d05d88)))
       (nd (nd (lf 0x41cbd188c00942905cd3) (lf 0x915a)) (nd (lf 0x3c5ee) (lf 0x41cf0388941d9f1)))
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

private def cosmoCert9P1 : Bucket4Set where
  depth := 9
  isEmpty := false
  entryBits := 35
  entryMask := 0x7ffffffff
  c1 := 2116076387
  c2 := 586161147
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe58501036021451c089cc2628010c11d6) (lf 0xaf0c489b0010c1476))
        (nd (lf 0x7cbc84d) (lf 0x1a420be004ee72058035d2af60010c1d77)))
       (nd
        (nd (lf 0x712710f00b1084be00e10d481) (lf 0x2773a832ffcb07294c81084be0cbb9d4ca))
        (nd (lf 0x6b08427dcb7dce8df802c38599) (lf 0x3ff2c218f)))
    let t1 : NatTree :=
      nd
       (nd
        (nd (lf 0x89cc263803bc8537) (lf 0x3e5e26e002c3888d))
        (nd (lf 0x1f553b21401f2f2524035d28958010c1df6) (lf 0x7fe5820101b484200c06908401802c38420)))
       (nd
        (nd (lf 0x3bc949d) (lf 0x1ff942c7f823694990))
        (nd (lf 0x99108288856285d97) (lf 0x7fe5838a2556e7153403e5e4cd807cbc584)))
    let t2 : NatTree :=
      nd
       (nd
        (nd (lf 0x46d2918002d275274020a2aad0010c1ca5) (lf 0x28753abd84bc84254801de421e0010c1c28))
        (nd (lf 0x405ce88c0010c218f) (lf 0x35553abd8304a172fc3590847e802c385c5)))
       (nd
        (nd (lf 0x234728bc4252e7133c11b4a2bc002c3844a) (lf 0x1639497c))
        (nd (lf 0xabb9cc03) (lf 0x19773b1e82b4e525f011b4a4f280b49c537)))
    let t3 : NatTree :=
      nd
       (nd
        (nd (lf 0x84189847) (lf 0x1ff9608eb0010c213b))
        (nd (lf 0xdf73a8bc1b4e5200c8d942eddbff2c1d77) (lf 0xbd21046a)))
       (nd
        (nd (lf 0xf650a91e0384357ec0161ce828010c1008) (lf 0x7feb12bf64a9a51490601ca25d802c385c3))
        (nd (lf 0x16d210587) (lf 0)))
    let t4 : NatTree :=
      nd
       (nd
        (nd (lf 0x690823f807cbc41f) (lf 0x5fb9d156))
        (nd (lf 0xffcb072e5ff8e2aa8943a9d1e6) (lf 0x4146139)))
       (nd
        (nd (lf 0x10c21f8) (lf 0))
        (nd (lf 0x15a72927a0384364b406908293807cbc4c7) (lf 0x24e728a4c28ce524f5ffac4c96856285da5)))
    let t5 : NatTree :=
      nd
       (nd
        (nd (lf 0x1a42132401f2f10840161c4660010c20fc) (lf 0x94b9c5b7))
        (nd (lf 0x416e74020751428ed807cbc5ee) (lf 0x35c4242d001de4a5880239457a)))
       (nd
        (nd (lf 0x252728a9e304a15140d554ecf8802c388a1) (lf 0x32c42137a3aca151401f942a28007cbc473))
        (nd (lf 0x2f773b3620b0e5108405a4e27d007cbc5c3) (lf 0x28753b3e24c6e7143c37142a2802e210550)))
    let t6 : NatTree :=
      nd
       (nd
        (nd (lf 0x1a6e753c407086c8180b49d559) (lf 0x1ffac4c8180d21057a))
        (nd (lf 0x104b9d4f1) (lf 0x2e973a8e85bae743680161c4cf0010c2808)))
       (nd
        (nd (lf 0xf2285cd3) (lf 0xffcb083f005a4ea588010c1cb9))
        (nd (lf 0x3ff5891fa) (lf 0x3e5e23e07b2858bc)))
    let t7 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x20dce818003bc84fa))
        (nd (lf 0x57c8424f45190849e802394992) (lf 0x20a2897002c38877)))
       (nd
        (nd (lf 0x2f82122da214a171e472142abe8113984dc) (lf 0xbf73a9900fca153380161c4ce002c38585))
        (nd (lf 0x20b739a7c2c0a1533844142a67023694803) (lf 0x4eae753202fdce69f023694563)))
    let t8 : NatTree :=
      nd
       (nd
        (nd (lf 0x52ca177bc20dcec16035109017) (lf 0x9dcec160010c1c08))
        (nd (lf 0x2b850bae4252e7271016108210802c38528) (lf 0x89cc4c80010c1cdb)))
       (nd
        (nd (lf 0x46884170c88108e82806ba50b8) (lf 0))
        (nd (lf 0x1b942c2e8113985cb) (lf 0xffc7144b803e5e401802c3857a)))
    let t9 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x3d108225002c384d4))
        (nd (lf 0x3484131c05a4ea14806b9c409) (lf 0x3ff2c1066)))
       (nd
        (nd (lf 0x3bc94fb) (lf 0xffcb077fc05a4e8da006ba554e))
        (nd (lf 0x790820f807cbc97c) (lf 0xffcb072bc0e24e81e807cbc5e2)))
    let t10 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x44e614900161c2a80010c209d))
        (nd (lf 0x248420b320a4a182dc0161c4de8010c20f3) (lf 0xffca182dc171082c28f449d4fb)))
       (nd
        (nd (lf 0x254d2929208da513700d5cec2c01139847c) (lf 0x468e5170c55dce300077394473))
        (nd (lf 0x5d2e7414405a4ea54802c38992) (lf 0)))
    let t11 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe58381068084170864942e648010c1dff) (lf 0x165b9c581))
        (nd (lf 0x1e010a1aa24c8417080161c23f8010c1caf) (lf 0x3e5e4d4003bc91b4)))
       (nd
        (nd (lf 0xd64209a8044e615e0069084468010c1066) (lf 0x10c728938060e520d80c1ca20f802c38527))
        (nd (lf 0x6050b93c06484108001de4a14802c38454) (lf 0xffcb076f0651084468113989e5)))
    let t12 : NatTree :=
      nd
       (nd
        (nd (lf 0x534a146e8339430e4002c38511) (lf 0x5d9428dd0a208557e))
        (nd (lf 0x2cee722cc4110843b80e10d05f) (lf 0x7fe583b60072e740f400860ecb8010c1440)))
       (nd
        (nd (lf 0x224728b080b8842670891ca4cd807cbc992) (lf 0x55dce5008f308552c))
        (nd (lf 0x1693a39401f2f10ac020a2ad20010c107b) (lf 0x4b862773c01de42430010c1d6c)))
    let t13 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x3318905f))
        (nd (lf 0x640c482f80e10d15b) (lf 0x1d450aba63886266d8419ca44f8010c1c70)))
       (nd
        (nd (lf 0x1751091a4) (lf 0xc2942e2f83d39484d))
        (nd (lf 0x145285daf) (lf 0x18142e2f829285d32)))
    let t14 : NatTree :=
      nd
       (nd
        (nd (lf 0x4414307b011398563) (lf 0x227311fa044e6200c01de48e50010c205f))
        (nd (lf 0x49908244007cbc9e5) (lf 0x16eb9d138)))
       (nd
        (nd (lf 0x24142c4e802c3846a) (lf 0xb942c238010c15e3))
        (nd (lf 0x7fe5838e00544260cc03e5e4600010c208a) (lf 0x1f2f24f403e5e293002c388d7)))
    let t15 : NatTree :=
      nd
       (nd
        (nd (lf 0x5a0c4e3f0010c1053) (lf 0x2ea2123a02e6e763ac25108450807cbc57a))
        (nd (lf 0x3ff2c1d97) (lf 0x39142e458010c11a3)))
       (nd
        (nd (lf 0x4043012004145551) (lf 0x31250bb721a6e752a405a4e243007cbc54f))
        (nd (lf 0x7fe583ad819ca176c0191084660010c1512) (lf 0x3c8420d811b4a26380e10d548)))
    let t16 : NatTree :=
      nd
       (nd
        (nd (lf 0x1ffac48a0bff2c2029) (lf 0x2f450b8e0590e5236c070868a08010c18bc))
        (nd (lf 0x161ca4040010c1d29) (lf 0x7fe50b9da574e525603a942e38002c38576)))
       (nd
        (nd (lf 0x2bc312ab42c0a1a0201b942813807cbc8a7) (lf 0xbf73a13c00430418c0161c4dc0eb2850a4))
        (nd (lf 0x570a1a020581428520882850a4) (lf 0x7fe583b4effcb051409d5ce84f033189971)))
    let t17 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0xe953a89e040a141ec05a4e221007cbc411))
        (nd (lf 0xe24e42c8010c14ce) (lf 0x448e5179c14942eb6007210498)))
       (nd
        (nd (lf 0x7fe50c1f800ef25564b19082a0037285440) (lf 0x24842135a19ca183f065dce850002c3847a))
        (nd (lf 0x195b9d4a9) (lf 0)))
    let t18 : NatTree :=
      nd
       (nd
        (nd (lf 0xb88427f80b942e0d804109c07) (lf 0x2088411501a54ea12954285d6b))
        (nd (lf 0x6953b07c01f2f177400860ed38010c1450) (lf 0)))
       (nd
        (nd (lf 0x8e1ca2ca0b418a0a6) (lf 0x10c11db))
        (nd (lf 0x27250aa2456d2745745adcec14877394594) (lf 0xffcb053381d108222806ba5034)))
    let t19 : NatTree :=
      nd
       (nd
        (nd (lf 0x40ca1745c5f8c48360236949eb) (lf 0xabb9c8ec))
        (nd (lf 0xb0e108475142af1835109429) (lf 0xffcb074a45d5ce476002c39c8c)))
       (nd
        (nd (lf 0xac50c0beffcb0418c0790846d8010c1da5) (lf 0x5842101003484139401de442c803bc8442))
        (nd (lf 0xd373a1901106281480790823700e10d4da) (lf 0x970c50cd0abb9c5c7)))
    let t20 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x30850b95e19ca177fc05a4e83b003bc911d))
        (nd (lf 0x1f553a9c400ef217e40161c4e600239452a) (lf 0x133b9d98c)))
       (nd
        (nd (lf 0x1010a02601ae9451401de483a802c389f7) (lf 0x8d1ca4f4802c3843a))
        (nd (lf 0xf050a0cc08da527540161c453802c3858a) (lf 0xef257700161c4150010c1c43)))
    let t21 : NatTree :=
      nd
       (nd
        (nd (lf 0xf88421c4171084388010c2031) (lf 0x3e5e472002c39d20))
        (nd (lf 0xffd6242bc34dce898803bc904c) (lf 0x431ca463002c38411)))
       (nd
        (nd (lf 0x1e450c13a08da52410089cc2c380b49d4e1) (lf 0x4cee755cc569ca40f0010c1538))
        (nd (lf 0xb1ca40f0010c1dbc) (lf 0)))
    let t22 : NatTree :=
      nd
       (nd
        (nd (lf 0x2f773ab3a5eee7461807908463002c3887d) (lf 0x9414302f907210943))
        (nd (lf 0) (lf 0x1f850c22001051773c0161c4e68010c148f)))
       (nd
        (nd (lf 0x3bc841210089cc28480b49d04c) (lf 0x34850b8102c6e74184089cc451803bc9076))
        (nd (lf 0x31250b8103e0842078089cc4f9807cbc574) (lf 0xb10840f0010c1dbb)))
    let t23 : NatTree :=
      nd
       (nd
        (nd (lf 0x668a146d4a65cea2780b49c5f9) (lf 0))
        (nd (lf 0x7fe583b9202d27447403e5e23c003bc94e1) (lf 0x4b86284e4579428da8010c1cbf)))
       (nd
        (nd (lf 0) (lf 0x2d275770020a2cdb0010c1cea))
        (nd (lf 0xffcb0710c40a4e83a807cbc98d) (lf 0xc68c4ee782e2105fd)))
    let t24 : NatTree :=
      nd
       (nd
        (nd (lf 0x40ca184ec0161c2420010c189d) (lf 0x17373a9820c0a1714405a4e889002c3881e))
        (nd (lf 0x143a9d96e) (lf 0x5e108e46043285c51)))
       (nd
        (nd (lf 0x5250a010071275168a8942804003bc9017) (lf 0x2ae50a01040ca1402020dce6343ff2c1d32))
        (nd (lf 0x14050a0100c884128808142804002c38943) (lf 0xac50a01008da517740161c4630010c20f6)))
    let t25 : NatTree :=
      nd
       (nd
        (nd (lf 0x10c1db0) (lf 0x2c385fd))
        (nd (lf 0x20ce511e0008610d00010c1115) (lf 0xe10d562)))
       (nd
        (nd (lf 0x7fe58439004ee710340161c22d8010c1c8b) (lf 0x15e50c31e1a6e742041f10822702e21044e))
        (nd (lf 0x7cbc594) (lf 0x569ca4c6874a9d872)))
    let t26 : NatTree :=
      nd
       (nd
        (nd (lf 0xffd62448c171084dc0010c1d32) (lf 0x670a1772403e5e404003bc945a))
        (nd (lf 0x300e5239050042804007cbc958) (lf 0x7fe583916601a517b803e5e4ea807cbc8db)))
       (nd
        (nd (lf 0x2bca175dc07086c548010c15d3) (lf 0x1ac50a3ac0a4a175dc01de48890010c113f))
        (nd (lf 0x412e74320509082bb006ba5015) (lf 0x7feb12acaffcb08680d29428eb007cbc593)))
    let t27 : NatTree :=
      nd
       (nd
        (nd (lf 0x4a21047a) (lf 0x1f2f241003e5e2f38010c21c8))
        (nd (lf 0xb7dcec04008085421) (lf 0xb1b9c460)))
       (nd
        (nd (lf 0x2c384d9) (lf 0x3ff285ccd))
        (nd (lf 0x25c313a2c2fc6252482fdce4ba804145057) (lf 0x17e313058158a1733405a4e80b807cbc595)))
    let t28 : NatTree :=
      nd
       (nd
        (nd (lf 0x2c38540) (lf 0))
        (nd (lf 0x384355e450084804003bc95e8) (lf 0x2e973b13456d2756f80161c4d6802c38596)))
       (nd
        (nd (lf 0x31250a010324a1402037dce8208010c218b) (lf 0x1d953b3042eca14310020a2836002c38498))
        (nd (lf 0x63942e4f002c384ee) (lf 0x3bc84b5)))
    let t29 : NatTree :=
      nd
       (nd
        (nd (lf 0x1ffac4cc88010c1d72) (lf 0x5250b972044e6164c07086cc88010c1def))
        (nd (lf 0x106285cb9) (lf 0x1ff960e65856286053)))
       (nd
        (nd (lf 0x2b850a0104688427342b142eef004109006) (lf 0x690a1402034dceaaa003bc946f))
        (nd (lf 0x4a0a1402055dce4d98113989d5) (lf 0x7fe58416e1b08421f40e5cea2d0010c185d)))
    let t30 : NatTree :=
      nd
       (nd
        (nd (lf 0x5250c31e03484229c03e5e295002c388db) (lf 0x299738b8c64c841628359082c500b49d46f))
        (nd (lf 0x690a187e0089cc221002c3846e) (lf 0x2da4213ee3b6e7133c2390821d02e2108a7)))
       (nd
        (nd (lf 0x680842730569ca2af0010c1cc9) (lf 0x3ff2c1d72))
        (nd (lf 0x499084e6007cbc8ef) (lf 0x58e5157801de4adf0010c10ab)))
    let t31 : NatTree :=
      nd
       (nd
        (nd (lf 0x15b49d5e8) (lf 0xd5ce211007cbc8c6))
        (nd (lf 0x252e713d405a4e8408010c20b7) (lf 0x6612757a05cdce84b0041454d8)))
       (nd
        (nd (lf 0x2273130001f2f20780161c4590010c1ccb) (lf 0x7fe5843163f4a1743005a4e25a804145c37))
        (nd (lf 0x1c4312b4801f2f27ac020a2c23802c38445) (lf 0x3aca1468c57108e900292860fc)))
    let t32 : NatTree :=
      nd
       (nd
        (nd (lf 0x2e973a1e019ca1725c089cc2f7007cbc8a3) (lf 0xfa10a97405ca180c403e5e2848010c1cd3))
        (nd (lf 0xab942eb5076285c97) (lf 0x7fe58206a3a8a1472403e5e4f9802c39c0c)))
       (nd
        (nd (lf 0x1ff96086e82e2109ab) (lf 0))
        (nd (lf 0xaf0c4c108ea285538) (lf 0x38ce526a858142e52867285dbc)))
    let t33 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0xdc50b8861b48411082fdcec7880b49d087))
        (nd (lf 0x10c2113) (lf 0xb49c803)))
       (nd (lf 0) (nd (lf 0xffd6255e47c9082b3874a9d034) (lf 0x2c3851e)))
    let t34 : NatTree :=
      nd
       (nd
        (nd (lf 0x202e741d03514287b807cbc921) (lf 0x1f0420a2801f2f267803e5e2c38010c10dd))
        (nd (lf 0x2a21202001ae964280161c432802c3844e) (lf 0xa2142e8a869b9d074)))
       (nd
        (nd (lf 0x7fe50c0a63602157800161c4480010c1035) (lf 0xef246b80161c486802c385f0))
        (nd (lf 0x1f0e511b42b142e75029286157) (lf 0x236944d4)))
    let t35 : NatTree :=
      nd
       (nd
        (nd (lf 0x8e1ca4d486d394442) (lf 0x1252108d7))
        (nd (lf 0x1dce526a4220c4e1b802c38961) (lf 0x1184240e403e5e4a5007cbc533)))
       (nd
        (nd (lf 0) (lf 0x2da42133c4b862760cb75ceaae003bc9087))
        (nd (lf 0xf1210902) (lf 0x779100600b0e1288008610748010c1cd2)))
    let t36 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0xbedce2c7004145c7e))
        (nd (lf 0x359ca26a036210418) (lf 0x498625360569ca26a0672861c0)))
       (nd
        (nd (lf 0x35ce8050010c1ce7) (lf 0xee7291321008410b40161c4a58010c1d64))
        (nd (lf 0x46d2892a0384360cc0161c4d08010c1146) (lf 0x181210408)))
    let t37 : NatTree :=
      nd
       (nd
        (nd (lf 0x4a5ce29d084189057) (lf 0))
        (nd (lf 0x26f738a744986242b43e842847007cbc90b) (lf 0xb2394480)))
       (nd
        (nd (lf 0x601a526a014942ed381139899e) (lf 0x7fe50bb4e2c6e722082010842302e2105a6))
        (nd (lf 0x72108c3) (lf 0x1252104ac)))
    let t38 : NatTree :=
      nd
       (nd
        (nd (lf 0x3aca1418c57942831867285063) (lf 0x5d44256d876dce47c802c389f4))
        (nd (lf 0x56285063) (lf 0x14410a2c01c0a1418c0161c2c38010c1cbd)))
       (nd
        (nd (lf 0x7072908808da52600035d2cf8802c3894c) (lf 0xeca9d145))
        (nd (lf 0x2a6420a504a0a174a455dce4e8802c384df) (lf 0x1f94285200e10d1fa)))
    let t39 : NatTree :=
      nd
       (nd
        (nd (lf 0x548a17400759428af83839442b) (lf 0x1ff8e2a408236945e4))
        (nd (lf 0) (lf 0x721428af8010c1db9)))
       (nd
        (nd (lf 0xffcb07590c10c4aa8823694442) (lf 0x21838a2106e7512c1710829500414505f))
        (nd (lf 0) (lf 0x29973a0680b8841350089cc4a4802c3855e)))
    let t40 : NatTree :=
      nd
       (nd
        (nd (lf 0xffcb07349ff960abe807cbc5e4) (lf 0x24c8422c8b19084b0807cbc46d))
        (nd (lf 0x5a4e28f8010c1847) (lf 0x3ff1c505f)))
       (nd
        (nd (lf 0x15b49d57b) (lf 0x624a184ecada4e8f0807cbc442))
        (nd (lf 0xffcb0717ccc24e8f0807cbc9a9) (lf 0x601a52678c034a2c38041461d9)))
    let t41 : NatTree :=
      nd
       (nd
        (nd (lf 0xc49430c58b5b9d417) (lf 0x1f2f260001de4a548010c14d6))
        (nd (lf 0x1a42121a570a1862c05a4e263802c3852a) (lf 0x2f484224000860eeb8010c1069)))
       (nd
        (nd (lf 0x5d8841714405cea9e0010c142e) (lf 0x1d108432803bc851c))
        (nd (lf 0xffca180a47c9082e2804145901) (lf 0x34dcea9e034a9d015)))
    let t42 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x1847292164b862876405a4e28e0010c1daf))
        (nd (lf 0x7792af600b0e230c0161c2d3002c384ac) (lf 0xf97892a00ef247840161c4230010c1c5f)))
       (nd
        (nd (lf 0x1677389122c6e762b809108e060010c19ea) (lf 0x1ffac4c54802c38871))
        (nd (lf 0xffcb0775c44142e658010c157d) (lf 0x7cbc9aa)))
    let t43 : NatTree :=
      nd
       (nd
        (nd (lf 0x20e420a3c08da51424089cc4600010c11ba) (lf 0x19e6949f3))
        (nd (lf 0x3bc903d) (lf 0xc68c50ec8026948a3)))
       (nd
        (nd (lf 0xc81898a9) (lf 0x2c3842d))
        (nd (lf 0x198c4c54803bc84c7) (lf 0x89cc26a0010c1d30)))
    let t44 : NatTree :=
      nd
       (nd
        (nd (lf 0x13b9cc26) (lf 0xffcb073c082dce2790113989a8))
        (nd (lf 0x6b9c80f) (lf 0x1de4892802c38567)))
       (nd
        (nd (lf 0x10c2062) (lf 0))
        (nd (lf 0x7feb121c04c6e724d075142cf501621055e) (lf 0x7fe58393c64084157807086870002c38442)))
    let t45 : NatTree :=
      nd
       (nd
        (nd (lf 0x3224209be44484137c0d5ce41c003bc90d1) (lf 0x4e4a144fc76dce691004145481))
        (nd (lf 0xc49430fc15321094c) (lf 0x58143068094b9cd22)))
       (nd
        (nd (lf 0x1dc21210605ca14068069084fa0023948a3) (lf 0x2c389ab))
        (nd (lf 0x2ac50bb10044e6125403e5e422006ba5566) (lf 0)))
    let t46 : NatTree :=
      nd
       (nd
        (nd (lf 0x189285db2) (lf 0x2c38418))
        (nd (lf 0x2ba728a6603484252c03e5e26a0010c1c9e) (lf 0x49ce525280161c481002c38808)))
       (nd
        (nd (lf 0xcf34a2f714cb9d872) (lf 0x26173a1cc3d1274344089cc2f2007cbc899))
        (nd (lf 0x5442507003e5e4f480414542e) (lf 0x2df73a80601ae961c8020a28c70010c1cf0)))
    let t47 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0xe050b8c802d27449403e5e240002c38514))
        (nd (lf 0x20a30cd004145d83) (lf 0x2c389fe)))
       (nd
        (nd (lf 0x1ffac4a6d0fc285ce7) (lf 0xffcb08188339430d0067285d89))
        (nd (lf 0) (lf 0x3b2a755987514288a877394921)))
    let t48 : NatTree :=
      nd
       (nd (nd (lf 0xc30848cc007cbc4bb) (lf 0xd2142efb046109455)) (nd (lf 0) (lf 0x6ba583e)))
       (nd
        (nd (lf 0x32242120e44484241c05a4e89a80414582c) (lf 0xffd62417c020a2c54804145492))
        (nd (lf 0x3e5e2b1804145d16) (lf 0x7cbc8fd)))
    let t49 : NatTree :=
      nd
       (nd
        (nd (lf 0xcadce8408f92104ee) (lf 0x416e7246805a4e85b003bc915d))
        (nd (lf 0x6c042ab4002c385f5) (lf 0x1ff9608af86e286062)))
       (nd
        (nd (lf 0xb88416580161ceef802c3893d) (lf 0x2a250bb2e17ee71554035d2a128010c115f))
        (nd (lf 0x3573a046ffd62542000860e800010c11b5) (lf 0x7fe58438038ce516540790824e00e10d508)))
    let t50 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe583a00ffcb046d4089cc482006ba544f) (lf 0x7cbc9cd))
        (nd (lf 0x9050a0a601f2f138c01de489a802c38894) (lf 0x41b9c42f)))
       (nd
        (nd (lf 0x3eaa742e0035cea09002c385a2) (lf 0x3e5e454007cbc491))
        (nd (lf 0) (lf 0x75942a670b3b9ccde)))
    let t51 : NatTree :=
      nd
       (nd
        (nd (lf 0x18142e7800e10d144) (lf 0xffd624510ada4e8d707028608a))
        (nd (lf 0x21942e780010c21c0) (lf 0x41b9c848)))
       (nd
        (nd (lf 0) (lf 0x985cea87003bc90b6))
        (nd (lf 0x50ea75538569ca28c83c211c1d) (lf 0x519ca28c81ab9d43b)))
    let t52 : NatTree :=
      nd
       (nd (nd (lf 0x13b9d00e) (lf 0x3ff5899fc)) (nd (lf 0) (lf 0x1123949ed)))
       (nd
        (nd (lf 0x25e420a5e00b0e23f40161c4018010c18ff) (lf 0x3ff2c20f6))
        (nd (lf 0x3264213423fca174c05190828c87121045c) (lf 0x6588416b0359084d08f12104d9)))
    let t53 : NatTree :=
      nd
       (nd
        (nd (lf 0x7fe5842ae601a5164c03e5e4c80010c11c9) (lf 0x7a72886403c8412c00161c2338010c1c97))
        (nd (lf 0x10c1ced) (lf 0x3aca155f4070868578010c1d6a)))
       (nd
        (nd (lf 0x7fe583a2affca142ac649430798010c10a4) (lf 0x6631225c01f2f172c0161c4be0010c1027))
        (nd (lf 0x514a177c83c884a35807cbc4f8) (lf 0x2e973b2786086244b9ff96087b8113985dd)))
    let t54 : NatTree :=
      nd
       (nd
        (nd (lf 0x3ff1c5971) (lf 0x7cbc578))
        (nd (lf 0x1c84281f802c38856) (lf 0x1ff96085215f2105a2)))
       (nd
        (nd (lf 0xffcb0725c6334a26288418942e) (lf 0x10c1d17))
        (nd (lf 0x5adce85b856285cdb) (lf 0x1ff960e768f00854fe)))
    let t55 : NatTree :=
      nd
       (nd
        (nd (lf 0x3610822d804145136) (lf 0x2e50a85c00b0e139400860e8a8010c1c1b))
        (nd (lf 0xf97917c00b0e254800860eb58010c10f7) (lf 0xb21ca258007cbc524)))
       (nd
        (nd (lf 0x30272881052ca1775c3d942834806ba54e2) (lf 0x300d293e62eae71308171084b801b394408))
        (nd (lf 0x15773898401f2f224dffac4aa40010c2157) (lf 0x1ff942a6b12939496f)))
    let t56 : NatTree :=
      nd
       (nd
        (nd (lf 0x10173a9340384365fc03e5e41b007cbc519) (lf 0xffd6265fc07086cfe007cbc49c))
        (nd (lf 0xffcb08340d15ce8e9894b9c8f9) (lf 0x69b9d49a)))
       (nd
        (nd (lf 0x3043132e23602147600161c2440010c1db2) (lf 0x3bc95d4))
        (nd (lf 0xffca17348569ca2ba067285cd2) (lf 0x60943074829285cd2)))
    let t57 : NatTree :=
      nd
       (nd
        (nd (lf 0xc1285035) (lf 0x2702122363aca140d45f1ca45f03f285035))
        (nd (lf 0x1d450b2b801f2f13140161c4b80010c1d89) (lf 0x35553a3cc1b8a140d4008610148010c1d0c)))
       (nd
        (nd (lf 0x2f7738a6c5bee714d86b14286e87c394893) (lf 0xba884aed00239447c))
        (nd (lf 0x790844a0010c1c64) (lf 0x37285c28)))
    let t58 : NatTree :=
      nd
       (nd
        (nd (lf 0xba5cea8c002c38408) (lf 0x24c3132021a6e74460070868918010c1dde))
        (nd (lf 0x3bc851f) (lf 0xd74a3cc00b0e707400860ec40010c101a)))
       (nd
        (nd (lf 0x3fae743a0089cc4f58010c2053) (lf 0x3cc21441824142a3b0010c20d0))
        (nd (lf 0xee7289f003843559403e5e2af002c384b0) (lf 0xffcb0817dff960ec4933b9d153)))
    let t59 : NatTree :=
      nd
       (nd (nd (lf 0x6a084777c88108eef8113988ef) (lf 0x1ffac4c19879109049)) (lf 0))
       (nd
        (nd (lf 0x358420bea624a177d8020a28568010c10c4) (lf 0x1ff960ed9002c3845c))
        (nd (lf 0x46d291fa02d275750035d2cb7002c385ac) (lf 0x2da420bea158a1844c0b108208802c3852f)))
    let t60 : NatTree :=
      nd
       (nd
        (nd (lf 0x388624638569ca208804145971) (lf 0x1f2f25bc01de4ae0803bc9081))
        (nd (lf 0x828b04200b0e20d80161c28c802c3841f) (lf 0x58e5104403e5e204002c3849c)))
       (nd
        (nd (lf 0x1ff960e5e807cbc4b0) (lf 0xffc7162a405a4e8e9002c384c7))
        (nd (lf 0) (lf 0x3ff58915b)))
    let t61 : NatTree :=
      nd
       (nd
        (nd (lf 0xa1d4e895833189551) (lf 0xc50848ad0b1b9d485))
        (nd (lf 0x15a7291fa252e737380134a23e0023948a7) (lf 0xc5084a1086b3948fd)))
       (nd
        (nd (lf 0x7feb12ac4ffcb071e4819434040fb285cbd) (lf 0xc49434040010c2110))
        (nd (lf 0x10293a936158a1a0202390842b002c38907) (lf 0x11050d0101c0a1a02004042e0a003bc9542)))
    let t62 : NatTree :=
      nd
       (nd
        (nd (lf 0x9d942eb20abb9c59f) (lf 0x27573b1e20b88423f403e5e4f68041460a6))
        (nd (lf 0x6c42105408da5172c07086cb48010c1ccd) (lf 0x7feb132d22eca1451805a4eaa1003bc91d2)))
       (nd (nd (lf 0x3206252040161c2e10010c1df2) (lf 0)) (nd (lf 0x33189481) (lf 0)))
    let t63 : NatTree :=
      nd
       (nd
        (nd (lf 0x18cd291de01f2f10c8035d2cc1003bc949b) (lf 0xffd62520400860e3c8010c195c))
        (nd (lf 0x5bae7540c05a4eae08010c1dc9) (lf 0x17c7289222c8e522a003e5e44f804146052)))
       (nd (nd (lf 0xd210467) (lf 0x8d1ca4e68b1b9ccaa)) (nd (lf 0xc23944e3) (lf 0xca210467)))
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

private def cosmoCert9Bad2 : Bucket4Set where
  depth := 6
  isEmpty := false
  entryBits := 20
  entryMask := 0xfffff
  c1 := 90470605
  c2 := 1443585407
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd
        (nd (lf 0x39ddf389cd) (lf 0x3c8a33c55e38803))
        (nd (lf 0x459b64597141d153c491) (lf 0x41d6b3c5333894c)))
       (nd
        (nd (lf 0x41daf3c90b38488) (lf 0x3c96f3c8a7385f5))
        (nd (lf 0x3c9e93c93d385c3384ac) (lf 0)))
    let t1 : NatTree :=
      nd
       (nd (nd (lf 0x41450) (lf 0x3c95838877)) (nd (lf 0x38454) (lf 0x458a9)))
       (nd
        (nd (lf 0x4548141d0c41caf384ee) (lf 0x3c8be3c52a38943))
        (nd (lf 0x411ba3c4f839c0c389bd) (lf 0x41c8b3c9aa3857638519)))
    let t2 : NatTree :=
      nd
       (nd
        (nd (lf 0x41cb93c5e7) (lf 0x41dd7384a238445))
        (nd (lf 0x388cc38421) (lf 0x410083c5c339c1d384d4)))
       (nd
        (nd (lf 0x3c99b) (lf 0x388563851138408))
        (nd (lf 0x41c513c9cd38599384df) (lf 0x3c80339c8c388d73843a)))
    let t3 : NatTree :=
      nd
       (nd
        (nd (lf 0x410353c9923c81e3855e) (lf 0x38907385c23845c3844e))
        (nd (lf 0x41c9741512410c43c519) (lf 0x41d3041c9e38871)))
       (nd
        (nd (lf 0x3c49c389cc38467) (lf 0x41df23852838411))
        (nd (lf 0x4505f389a1385a2) (lf 0x410dd3c8c6389f73893d)))
    let t4 : NatTree :=
      nd
       (nd (nd (lf 0x4115f38514) (lf 0x41d88411b53c9ed)) (nd (lf 0x41d64) (lf 0x41d003c574)))
       (nd
        (nd (lf 0x41d6a3c9a93c8fd) (lf 0x455a43c8993858a))
        (nd (lf 0x411a341146410f73c921) (lf 0x4113f3c59439d05389ad)))
    let t5 : NatTree :=
      nd
       (nd
        (nd (lf 0x41def39d20) (lf 0x3c98d3c94a3c4423846a))
        (nd (lf 0x4157d3c584385ac) (lf 0x3c97c3c8083888d)))
       (nd
        (nd (lf 0x41cf041c5f414ce41063) (lf 0x3881e))
        (nd (lf 0x3c8db3844a) (lf 0x4512e3c4e3385c5)))
    let t6 : NatTree :=
      nd
       (nd
        (nd (lf 0x4107b3c4733c408) (lf 0x41dc941dbb3c52638540))
        (nd (lf 0x4518e41d9741cbd) (lf 0x4555141c79)))
       (nd
        (nd (lf 0x3c4d4388903856738442) (lf 0x3c5953c421))
        (nd (lf 0x411d63897c3886538808) (lf 0x3c4b0)))
    let t7 : NatTree :=
      nd
       (nd (nd (lf 0x41c083c5e23c47c3c411) (lf 0)) (nd (lf 0) (lf 0x388b23851e)))
       (nd (nd (lf 0x410a438961) (lf 0x41c703c54f388fd)) (nd (lf 0x3c57a38420) (lf 0x38484)))
    nd (nd (nd t0 t1) (nd t2 t3)) (nd (nd t4 t5) (nd t6 t7))

private def cosmoCert_9 : CosmoStepCert where
  p0 := cosmoCert9P0
  p1 := cosmoCert9P1
  bad2 := cosmoCert9Bad2

private theorem cosmoCert_9_init :
    cosmoCert_9.p0.contains (packCosmo0 0 0 0) = true := rfl

private theorem cosmoCert_9_p0_c0 :
    checkRange (cosmoCert_9.p0.checkBucket (checkP0Entry cosmoDFA_8 cosmoDFA_9 cosmoCert_9))
      512 6 0 = true := rfl
private theorem cosmoCert_9_p0_c1 :
    checkRange (cosmoCert_9.p0.checkBucket (checkP0Entry cosmoDFA_8 cosmoDFA_9 cosmoCert_9))
      512 6 64 = true := rfl
private theorem cosmoCert_9_p0_c2 :
    checkRange (cosmoCert_9.p0.checkBucket (checkP0Entry cosmoDFA_8 cosmoDFA_9 cosmoCert_9))
      512 6 128 = true := rfl
private theorem cosmoCert_9_p0_c3 :
    checkRange (cosmoCert_9.p0.checkBucket (checkP0Entry cosmoDFA_8 cosmoDFA_9 cosmoCert_9))
      512 6 192 = true := rfl
private theorem cosmoCert_9_p0_c4 :
    checkRange (cosmoCert_9.p0.checkBucket (checkP0Entry cosmoDFA_8 cosmoDFA_9 cosmoCert_9))
      512 6 256 = true := rfl
private theorem cosmoCert_9_p0_c5 :
    checkRange (cosmoCert_9.p0.checkBucket (checkP0Entry cosmoDFA_8 cosmoDFA_9 cosmoCert_9))
      512 6 320 = true := rfl
private theorem cosmoCert_9_p0_c6 :
    checkRange (cosmoCert_9.p0.checkBucket (checkP0Entry cosmoDFA_8 cosmoDFA_9 cosmoCert_9))
      512 6 384 = true := rfl
private theorem cosmoCert_9_p0_c7 :
    checkRange (cosmoCert_9.p0.checkBucket (checkP0Entry cosmoDFA_8 cosmoDFA_9 cosmoCert_9))
      512 6 448 = true := rfl
private theorem cosmoCert_9_p0 :
    cosmoCert_9.p0.checkAll (checkP0Entry cosmoDFA_8 cosmoDFA_9 cosmoCert_9) = true := by
  apply Bucket4Set.checkAll_of_checkRange
  have h_0_0 := checkRange_of_halves cosmoCert_9_p0_c0 cosmoCert_9_p0_c1
  have h_0_1 := checkRange_of_halves cosmoCert_9_p0_c2 cosmoCert_9_p0_c3
  have h_0_2 := checkRange_of_halves cosmoCert_9_p0_c4 cosmoCert_9_p0_c5
  have h_0_3 := checkRange_of_halves cosmoCert_9_p0_c6 cosmoCert_9_p0_c7
  have h_1_0 := checkRange_of_halves h_0_0 h_0_1
  have h_1_1 := checkRange_of_halves h_0_2 h_0_3
  exact checkRange_of_halves h_1_0 h_1_1

private theorem cosmoCert_9_p1_c0 :
    checkRange (cosmoCert_9.p1.checkBucket (checkP1Entry cosmoDFA_8 cosmoDFA_9 cosmoCert_9))
      512 6 0 = true := rfl
private theorem cosmoCert_9_p1_c1 :
    checkRange (cosmoCert_9.p1.checkBucket (checkP1Entry cosmoDFA_8 cosmoDFA_9 cosmoCert_9))
      512 6 64 = true := rfl
private theorem cosmoCert_9_p1_c2 :
    checkRange (cosmoCert_9.p1.checkBucket (checkP1Entry cosmoDFA_8 cosmoDFA_9 cosmoCert_9))
      512 6 128 = true := rfl
private theorem cosmoCert_9_p1_c3 :
    checkRange (cosmoCert_9.p1.checkBucket (checkP1Entry cosmoDFA_8 cosmoDFA_9 cosmoCert_9))
      512 6 192 = true := rfl
private theorem cosmoCert_9_p1_c4 :
    checkRange (cosmoCert_9.p1.checkBucket (checkP1Entry cosmoDFA_8 cosmoDFA_9 cosmoCert_9))
      512 6 256 = true := rfl
private theorem cosmoCert_9_p1_c5 :
    checkRange (cosmoCert_9.p1.checkBucket (checkP1Entry cosmoDFA_8 cosmoDFA_9 cosmoCert_9))
      512 6 320 = true := rfl
private theorem cosmoCert_9_p1_c6 :
    checkRange (cosmoCert_9.p1.checkBucket (checkP1Entry cosmoDFA_8 cosmoDFA_9 cosmoCert_9))
      512 6 384 = true := rfl
private theorem cosmoCert_9_p1_c7 :
    checkRange (cosmoCert_9.p1.checkBucket (checkP1Entry cosmoDFA_8 cosmoDFA_9 cosmoCert_9))
      512 6 448 = true := rfl
private theorem cosmoCert_9_p1 :
    cosmoCert_9.p1.checkAll (checkP1Entry cosmoDFA_8 cosmoDFA_9 cosmoCert_9) = true := by
  apply Bucket4Set.checkAll_of_checkRange
  have h_0_0 := checkRange_of_halves cosmoCert_9_p1_c0 cosmoCert_9_p1_c1
  have h_0_1 := checkRange_of_halves cosmoCert_9_p1_c2 cosmoCert_9_p1_c3
  have h_0_2 := checkRange_of_halves cosmoCert_9_p1_c4 cosmoCert_9_p1_c5
  have h_0_3 := checkRange_of_halves cosmoCert_9_p1_c6 cosmoCert_9_p1_c7
  have h_1_0 := checkRange_of_halves h_0_0 h_0_1
  have h_1_1 := checkRange_of_halves h_0_2 h_0_3
  exact checkRange_of_halves h_1_0 h_1_1

private theorem cosmoCert_9_p2 :
    cosmoCert_9.bad2.checkAll (checkP2Entry cosmoDFA_8 cosmoCert_9) = true := rfl

private theorem cosmoCert_9_check :
    cosmoCert_9.check cosmoDFA_8 cosmoDFA_9 = true :=
  CosmoStepCert.check_of_parts cosmoCert_9_init cosmoCert_9_p0
    cosmoCert_9_p1 cosmoCert_9_p2

/-- Day-9 inclusion step: every atomic factor of `audioactive u` for
`u ∈ cosmoDFA_8` (`u ∈ DayOne`) is accepted by `cosmoDFA_9`. -/
theorem cosmoStep_9_sound (u v : List Sym)
    (hu : cosmoDFA_8.acceptsNat (u.map fun a ↦ a.toFin.val) = true)
    (hu_day : u ∈ DayOne) (hv : IsAtomicFactor v (audioactive u)) :
    cosmoDFA_9.acceptsNat (v.map fun a ↦ a.toFin.val) = true :=
  CosmoStepCert.sound cosmoDFA_8 cosmoDFA_9 cosmoCert_9 cosmoCert_9_check
    rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    u v hu hu_day hv

end

end Papers.arxiv_2409_20341

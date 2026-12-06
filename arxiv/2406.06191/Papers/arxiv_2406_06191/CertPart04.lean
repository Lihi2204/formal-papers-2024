module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On the
   unique solvability of the simultaneous Pell equations $x^2-ay^2 = 1$ and $z^2-bx^2 = 1$",
   arXiv:2406.06191 (v1), https://arxiv.org/abs/2406.06191v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_06191.CertDefs

/-!
# Algorithm 1 Kernel-Checked Certificate Part 04 (`450 ≤ b ≤ 641`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`450 ≤ b ≤ 641`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_007 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 450 (packHex 0 [
                0x40000000000002ab8,
                0x5f9f8a8670622687e48f110140c0eae5ca063c9691f48659,
                0x426e655807804d000dd40e0800b2e80f0fb107d0a8f80003,
                0x40404000183697dc66c6d926008400022250bfd2e6c93d2e]))
              (.leaf 451 (packHex 0 [
                0x200000,
                0x104193c93e9728f6b282f307a06840242d88020,
                0x21d06868e8c88ac6a80000a220200082cf704ef229d15bc])))
            (.node
              (.leaf 452 (packHex 0 [
                0x6000000000001922faecd77ec49191f0533e315,
                0xe1c981a88d4a081b6abb414fb697ed53f401800032ac6060,
                0x2f9afbc43ce86496cc000030186000b734f615682136992]))
              (.leaf 453 (packHex 0 [
                0x2400000000002919974fb15cd128add743ec5c0b0c911,
                0x4a12360c58607c75f48c26d3b5470fa02e01b4003e9470a0,
                0x12f95079e534f3e180000034189000253ae515dd301f02a]))))
          (.node
            (.node
              (.leaf 454 (packHex 0 [
                0x8000000000000016cb49c551,
                0x7e72a9e2df384a044801c7b648100032c1c8f5678c7e8c0]))
              (.leaf 455 (packHex 0 [
                0x9000000000002831fbbd040e2a83f80dbe29,
                0xb14a1a4c17129ca1000000000000006717ff6d8ed4ef9b8d,
                0x51a1a14813e809281121c000000000000000f862e58fdb2e,
                0x2a7852f5c1480f1003a24203020b26cc779750caa37d005b,
                0xb89182800202297db3b141ee5b002200024a142801bc4,
                0x8720987eabc5b200003a081400c497e6e0e0fef9a1b80000,
                0x5c30a0025e8c0d524ad88ee500890002638f593615a33036])))
            (.node
              (.leaf 456 (packHex 0 [
                0x180000000,
                0x219d254aeb14d24de1df4d55ac0c0de13f2171d125850,
                0xd27ac2279ab39b10f72bbd09408ac03a390,
                0x9084044f33bd37195c1846806403c00092a8e0c0026e970e,
                0xab4dd6ecb2800d0000b88a0c002bb4510887fbf9e0b00000,
                0x743060002ac0a69667c61fc4c0860008597aa00fc5fd70ee]))
              (.leaf 457 0x1000b8199fe573b550ee6))))
        (.node
          (.node
            (.node
              (.leaf 458 (packHex 0 [
                0x8000000000000fdca5b1eca8427c68a19,
                0x963112816a81202c4a0c0000000000000004b92160e934c7,
                0x44c94c5608005480101b8e10002a4fd24cef30ada8680003,
                0x9840a002ae6b00276a7bcb6d4109000e6a791a6750d9d8e0]))
              (.leaf 459 (packHex 0 [
                0x30000000000004956906a92914be70565,
                0x2daf0f010d80afc0ca040193f012b117742befcc0110001c,
                0x1c60200069bde7b40db28cba41030004d373cff4a8d05f6c])))
            (.node
              (.leaf 460 (packHex 0 [
                0x180000000000219b552ffa148f35662ddd7b1c0c8f116,
                0x501bda3a58456612c278e523deb514c03402080053007060,
                0x3d25d3ec01e30d5b5800003c18600027494ef0f7fed9cba]))
              (.leaf 461 (packHex 0 [
                0x3000000000000000a0150a11c,
                0x4e5b631003ad832028200bb3c4080002bad9e278e7839526]))))
          (.node
            (.node
              (.leaf 462 (packHex 0 [
                0x50000000000020b82a,
                0x11ec505556942348f878bb0fa20f669e5090000000000000,
                0x963afaf78dfc15216367f270c60cd406fa7c910000000000,
                0x55c5110608a6f9b4d7228e0d00a8003298101dc72dc,
                0x965e06e5623ba900d808a0016ec1c300f6e37d1c35f81a27,
                0xb600380005311828002b10969f24a2c9e69001700012d143,
                0x2739e4abaf04d8b67500002206180059a9076ebb594d88,
                0xb820a000cc5f791c7f20ab26008a0003e86277b8e7b590a2]))
              (.leaf 463 (packHex 0 [
                0x8000000000000000a3bbe994,
                0x30b15863298982801d6006f184010009aaea0fec66cf095e])))
            (.node
              (.leaf 464 (packHex 0 [
                0x400000000000001d9,
                0xdfe6fdc3889cebb9ae530b60b7805cc0090614c3fe7bdc3f,
                0x8db905480580328006e10e08018ab123a036312fb6500002,
                0x8404002efb3dc0ea5bdd2ba0084000af2e39ba9367bd3c2]))
              (.leaf 465 (packHex 0 [
                0x400000000000015f8,
                0x447635c280152d71f14d0f010e00b04f0a061b8452b203be,
                0x1bbfa73806c043800b230e08001042a1ee04829b2a880002,
                0xd0404000855d2a41ff76a2db4084003ad4fcf38bc73c3d92]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 466 (packHex 0 [
                0x200000,
                0x5ead85f154b0e09bbb4cabb511e15a410acdca020,
                0x12d2818ff82f4d14b40001ba2020007493e0c57a9df065c]))
              (.leaf 467 (packHex 0 [
                0xc000000000006e0f947e500d8af899e035a940b0c711,
                0x1011cf92582091cce3c1e0fb4b6c05602e01b0003d8c7020,
                0x1a6cec6da19b6e2b58000034183001526e1ce45ca11032a])))
            (.node
              (.leaf 468 (packHex 0 [
                0xc0000000000009e7e18559629ccb3290b6d922582,
                0xdf824e7b9414000000000000006516af679cd9f099957efc,
                0x1a815e006c432020342388cc0f72f39774500530009ec181,
                0x80164641511236aa113c000074080c009508e065fc185bed,
                0x78206001140b86fb4c745c0dc0860004a77a0b2fa1454842]))
              (.leaf 469 (packHex 0 [
                0x9000000000000039ef013f20562a457e0,
                0x6ddd08a07bc03012c90c0065352b763767c5ead400a0000b,
                0xd450c00a1a9ab66613506a03c10b00045c75c457b1d091ee]))))
          (.node
            (.node
              (.leaf 470 (packHex 0 [
                0x50000000000000986d,
                0x55197930bc9841ab5a30d40e440856fc9080000000000000,
                0x531eeff7d108b909bbe2a0840598011c78e0c006ed2ebf,
                0x6a3648bf1e801180012f0a0c006044635c80883e3df80000,
                0xa030600136a59ff27d9ee868408500039acdd430d91d2c64]))
              (.leaf 471 (packHex 0 [
                0x200000,
                0x24c97620a69971d5c1353048033000af707020,
                0x2058ace095fd7ca6b40000581820003602a1cc1574af9e0])))
            (.node
              (.leaf 472 (packHex 0 [
                0x3000000000000038454943fec8fb4d0f0,
                0x9f6b0c20c8806b6a090400ca6a7ac18e0bd30ec000dc0014,
                0x38602000895e734b73186c7d4103000366599381c7bd1072]))
              (.leaf 473 (packHex 0 [
                0x2400000000003d4d4d3ec2a64c710231ac40b40c8f,
                0x416c21ccb7a58800000000000041b7163def528edff0e27d,
                0x930ea10380a50d0a0e000000000000001a4f94c3a4bf4506,
                0xe742e0e00b9003b2110193c0e429652c560b8b3200d0083,
                0x152e1c2801a16dc99f37927ba21002e0003cb182801108,
                0xd23e185476ddde0000568814003a83dd324379bc52b80000,
                0x7c30a001bd619b7c85effe9fc0890002479dde0fcc7e4cfe])))))
        (.node
          (.node
            (.node
              (.leaf 474 (packHex 0 [
                0x300000000000001606596c58a747855ec,
                0x23b309e0980043b0c904002f7a3609a77d9b73c000b8000e,
                0xdc504000dc6b6bf513dde1c74103000307883d9e3bed9e28]))
              (.leaf 475 (packHex 0 [
                0x10000000000092fb740c4d499c537810c2367c0d,
                0xfb17ae1ec2e45830000000000000009386248d856cc0300,
                0x843305e0498014350804001e976a45e3c80a271c00700006,
                0xa0504002805874924db45ca6c10400022c3ae5c64842d5a0])))
            (.node
              (.leaf 476 (packHex 0 [
                0x80000000000071d27c1cdbdc6d24eca3c,
                0x30931521b1c184b28a0c000000000000000692819e12e89d,
                0x278f5ede08c0608014210e1000624ec5b4931b79a0680004,
                0x2840a001e0ec224fc4964d73410800085cd41171fcba6ca2]))
              (.leaf 477 (packHex 0 [
                0x180000000003c,
                0xc91300a50366cba30da189ee40d9101a6624df9458300096,
                0xc93d314f277beb6003c0003a028600035828295f3d115bba]))))
          (.node
            (.node
              (.leaf 478 (packHex 0 [
                0x80000000000000053dff7f77,
                0xa295adab8a0f83402aa00ce984010006d251e6b43c30133a]))
              (.leaf 479 (packHex 0 [
                0xc00000000003b32f09e9fce29aa09f182ffcc0d10218,
                0x86209d705822230402ddb84472323b00360228005c007020,
                0x257c6b626d5d984e480000401830002fd646c42bc84d8ac])))
            (.node
              (.leaf 480 (packHex 0 [
                0x700000,
                0x1d9a67c3a77195e16a8ccbbb189b0c0409eee050c0,
                0x4c82a3ce7d98be8ed51b2eb08006fc0288a4,
                0x814a45548ea44e8f85f43f4068040800a570e20021aa4d73,
                0xa1abc8423200128001518a2000723bc3f0078505b2e80001,
                0x5841000617820e19051419e5c10f00028a443e8c0e938818]))
              (.leaf 481 (packHex 0 [
                0x202e52,
                0x75c79b86a505c9000b000159e30300021cfe94f4024e264e])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 482 (packHex 0 [
                0x38000000000af41683571fb972ac8e7e1c19781d26c3f986,
                0x4892cb0c0000000000002242014a9e4b71155965abde1d02,
                0x28145721414000000000000001e8eedd01fd039154791bc,
                0x1581040041d8202003dd0278147b0ebc7f900410006a9181,
                0x8002cd35651d41b4ed84000056080c00427c8f48c305a9c7,
                0xe82080011758caeca0a550b1408700088eba1fd1936d812a]))
              (.leaf 483 (packHex 0 [
                0x300000,
                0x247941e25adfa02a1424a3510c0b8d2127e1460205,
                0x8b0000000000007f50138253c0236a9f5f996f0f411580b8,
                0xb84a1400000000000001cbf657614c11ab9bf816a611c104,
                0x8068aa12240000000000000008fd1f55f8c178222a4bfc14,
                0x80f4003b4e20418c74d74e1a8ba4e208801800e400219a38,
                0x70070824fc2435aa97e90006a000984306000b3070fecf19,
                0x8452c00320002b2287004bc3b89121bb957296000061103,
                0x8005c2a4a28df88bfa2800000d861c0076b3489dbbb719aa,
                0xa820e001b476d04cc37139b8408c000436487d646f2b6612])))
            (.node
              (.leaf 484 0)
              (.leaf 485 (packHex 0 [
                0x300000000,
                0x8bb7c71063c07ee9946b33dbc0b8d3128814721e58a0,
                0x3d3cf796979b16d221021b08e08280347a0,
                0x9102edbff42240ecafa48c406003900086b0e1c013ce62e9,
                0xb7a20597ca000c8000ac8a1c04b89efd4f528854caf00000,
                0x6c30e000ea9f6232096f8442808c0005116b7522d7396ade]))))
          (.node
            (.node
              (.leaf 486 (packHex 0 [
                0x1c0000000002be590134b8241,
                0xa2d5a1b2288140f1371ff432af62586000000000000155fa,
                0x6dd39fb4a6c6765c2470e810240a3d8c90a0000000000000,
                0x1791316a3c80b1c44805160ac08280211a90100493a9efe,
                0x2e9c9176c200210003580c0c00af13cba675af618b980002,
                0xb04060023d8431d199096ab5c107005fe7a5d2500b3b434e]))
              (.leaf 487 (packHex 0 [
                0xa0507832,
                0x1b0549577a970200156004172381000b505a3fd3783842d6])))
            (.node
              (.leaf 488 (packHex 0 [
                0x700000,
                0x1eed97a0a483e4e0279f45d489c0c220a194050c0,
                0x8d1b88ca352b6c421795c108007080291a4,
                0x8159d484b413a05c2bbcfb4068041000a748e20007defd6d,
                0xc463dea06e80128001540a20019320ccda156b98b0780001,
                0x5841000639cd25046d149f6a410f000417b723108baeecd2]))
              (.leaf 489 (packHex 0 [
                0x800000000000,
                0x90fd82e8f73c426cc982b37fc0d10418da2156145810006d,
                0x46933ada6347bd6003a000372282000350b0b1eb794a9a04])))))
        (.node
          (.node
            (.node
              (.leaf 490 (packHex 0 [
                0x3000000000000965026c724011d3747e2,
                0x22b714619f81699aca0406aed181e519d5e919280168002d,
                0x54602002c9cefd4b680586a401030002bf96d04f005aeb90]))
              (.leaf 491 (packHex 0 [
                0x100094,
                0x4dc25a96a73393600600007f42810003391e250c4f1564ba])))
            (.node
              (.leaf 492 (packHex 0 [
                0x80000000000021721,
                0x1f80c0e749469df5f11f1561bc0193fb8a0dd84fc1b79399,
                0xb8bade8408c0628014b10e1400e66a9b0b8bc07784580004,
                0x3c40800165941ac5c121b3ec81080003d27857f6ae3f8232]))
              (.leaf 493 (packHex 0 [
                0x602ad3,
                0x2c1ef287d80312009800112030a000b115fdfcaa708415c]))))
          (.node
            (.node
              (.leaf 494 (packHex 0 [
                0x3000000000000000d5313f089e7d13902,
                0x71db06805440195e080400247331e83eac6c8914007c0007,
                0xb45040002e38132946099d9d41030002f85f552d398f1ece]))
              (.leaf 495 (packHex 0 [
                0x240000000000b09345ae4fe9af2877733732740d0f,
                0xb179a1e9818588000000000000093050bc97048175d5246b,
                0x10ee10bc0ae0a8a0e000000000000006a8614ae25eaee3e,
                0xdca9de0e40be003de1101983a0a190bd3a3cd0f4d00d8086,
                0x16001c2801d2c58ad2c71e0c1dd002f0003e914280117c,
                0xa1dae71aea3e00000058881400706cb5bd803e1e4e700000,
                0x7c30a00262456bc6858d5b84c08900027ea24b61efe67e5a])))
            (.node
              (.leaf 496 (packHex 0 [
                0xc00000000014869fb4230b3e132e83e2e101c0e9361f,
                0xbe321efc582437eaf774ce6a6c2e89203e0290007a487020,
                0x5c43e429d032acdf000004a18300170949101fdaa20a1e]))
              (.leaf 497 (packHex 0 [
                0x300000000000174bfc33d7efb861ac94c973115,
                0xc1c481a1088a0402369f7806bd17bae3a4017c0031cc6020,
                0xcebddd93dd14ff22c00002e183000348310c9b57594f52]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 498 (packHex 0 [
                0x300000000000000dc6c9402b716c967c1,
                0x8b2b09a090c03e5bc904004097f40b951526cf3800b0000e,
                0x4504000e655131177cca0e541030006a4402674c834ac1a]))
              (.leaf 499 (packHex 0 [
                0x28000000000028e063d0b,
                0xb884931ec4e4efbe8171aa25b02a0a2cb080000000000000,
                0x19fe9c2ded5d7a49e81ffe0e80c30040b8900c0130f2ac6,
                0xefe0e31a95001f80031d0c08005f5b1e88b6bd6da1100001,
                0x30304000cff3852c5a8c8e54c0850002b7a27bea37e21642])))
            (.node
              (.leaf 500 (packHex 0 [
                0x60000000000003632effc152b30bd05e3,
                0x20e1138183c14274ca080a03f06c22d4151dd35801580029,
                0xf06060008650650d1302ad560106000510d4a9301df480c2]))
              (.leaf 501 (packHex 0 [
                0x18df44164,
                0x70313a8048ef01900fa00271e38400027ae5c7ea21451ce8]))))
          (.node
            (.node
              (.leaf 502 (packHex 0 [
                0x800000000001,
                0x1bcfaf70f6a76f2cc8ad0624c0b8d512da150a7e58100545,
                0xffce67db412f20c00320002ba2820002f5c8c705f353dc5e]))
              (.leaf 503 (packHex 0 [
                0x40000000000007511,
                0xd1521f91b61675d40ac313417d0138f60a06881b25c92834,
                0xb643f1280800578011120e08003438ebea979ac175c00003,
                0xb84040004b2dd3643eea0aba810400046e8f434dd4b24012])))
            (.node
              (.leaf 504 (packHex 0 [
                0x1c0000000000a031b502ed6b2,
                0x9cf4738ba73fc0e11f1c942a14e05860000000000000a445,
                0x485963316808f124fcb0d80ea808b93c90a0000000000000,
                0x3def907867d6100baa04e0a4078001cef1010052be336d,
                0xdf4933b947801e8002ff8c100607c1ed5f5951ac3b880002,
                0x7c4080090ec927bbe0d100ee010700027282405deaf0c002]))
              (.leaf 505 (packHex 0 [
                0xc0000000000026ef09a1b003b186b565c87b62d03b70389,
                0xf51414000000000000011d76f04a118561302c75cc1f01b2,
                0x9a57202039f9785376bd7003ad40063000d251818015e4,
                0x5af69e56061fd700008f080c01221f5caffc64c710380000,
                0x603060006f92fb68d89b41f8008600027d590cfb7d585f82])))))
        (.node
          (.node
            (.node
              (.leaf 506 (packHex 0 [
                0x5000000000001cfafc,
                0xa457afe0b89d01b155f8c610f811a6e25090000000000000,
                0x2e68faf9cbf13ca58b63d2b0d00dcc07e0cc910000000000,
                0x3be3bc5f88cadd598efd0a0d80b3803841901ccc9a8,
                0x1fc47ed31406c480e009200191b1c300fda3e5091099ee74,
                0x9d003b00059a18300140462c5bceddf2f5f0018000140143,
                0x207d1d112b9054e76d000023861800783f8d1c4b267a0b,
                0x9820c0006703041c252bc610808a000a1d9b484e7610fe4a]))
              (.leaf 507 (packHex 0 [
                0x180000000,
                0x22c32859f2b8fe6b0152e09f77c0e1181b7e2773685850,
                0x3803f7bcab7e7be442613850b40b5005aa34,
                0x9083f8e04044cbf6947a12407404a800d038e0c014512a1c,
                0x6761e1603d800f0000ef0a0c0065ec85a9e7029ea6880000,
                0x88306000b14cb295eac0da10408600031373c7224e8508de])))
            (.node
              (.leaf 508 (packHex 0 [
                0x1468b78c4,
                0x6b590d70e86301f014a003ddc382000e09d0ab3d64b8539e]))
              (.leaf 509 (packHex 0 [
                0x3000000000000034d81ddd7bf,
                0x7bc08b06ceeb86f0798049ed64870004037f9de90f10fe0e]))))
          (.node
            (.node
              (.leaf 510 (packHex 0 [
                0x380000,
                0xa94a8aa3fac4972651a6ca1e8ad0e140cedfc5060,
                0xa44522fe7cd91c97940dbb08c07fc032bf0,
                0x90bbd161222c5cab9471dac070048800c728e1000b65a8e9,
                0xb2da052bb500148001868a1000dd7abdc42808e2df280001,
                0x7c40800132fe6fd8c3107ed2410700116acccdb9fb5712ce]))
              (.leaf 511 (packHex 0 [
                0x800000000000,
                0x916800c4e1b71e8e2481267140c0db138016426458100377,
                0x14914d417c3640200320002ce28200038b3f177dbce851b6])))
            (.node
              (.leaf 512 (packHex 0 [
                0x60000000000001c1c1c142007d2019aba,
                0x356710c13c80e5e60a0804c54db0c6c0d7502fc4012c0021,
                0x6c606002ae4807a90a0e7c7f410600066b164984f567f7a6]))
              (.leaf 513 (packHex 0 [
                0x200000,
                0x3e97f7d0a0dbb70c1504905403f400fbd48020,
                0x1105770e7aea850a3400006a182000890a5a3bb3800a436])))))))

/-- Kernel-checked Algorithm 1 certificate for `450 ≤ b ≤ 513`. -/
theorem certChunk_007_ok : ∃ node : CertNode, verifyNode node 450 513 = true :=
  ⟨certChunk_007, by decide⟩

private def certChunk_008 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 514 (packHex 0 [
                0x280000000000641803a59,
                0x208142b2e2f692458171b226b42bf334b080000000000000,
                0x44e91ccded1aa8e01115f20ec0c70042ff100c01bc293b3,
                0xbba9d590f080200003310c080024111bf657411d54f80001,
                0x343060015cdce6142913eade408500049189c498749f31ca]))
              (.leaf 515 (packHex 0 [
                0x4000000000000241b,
                0xa7938ce07ca35165e16b0fc11fc0c409ca06977f1fdf16ff,
                0x595d3e6c070047000c018e080035f5006559b7a83c680002,
                0xf0404000775ca000579a6337808400584185662b06314d74])))
            (.node
              (.leaf 516 (packHex 0 [
                0x400000000000011b3,
                0xd6c6d32f87eb4428c95b0f611840bbbf4a06d3db6ba3e6b6,
                0xd24908c406c045800b9f8e0800509338ea0872231b980002,
                0xe0404000350fd6c596cdb24100840018d3d9fdbdbe1b7c9c]))
              (.leaf 517 (packHex 0 [
                0x30148c,
                0x98de2476e3043d2008a000e943050002e7fe43e7e13b0cee]))))
          (.node
            (.node
              (.leaf 518 (packHex 0 [
                0x5000000000000363df,
                0xe12f9fc3281b69001c710c13c80e5f70a080000000000000,
                0x25ff8c98562d5de4f9486e0a0074801b64100c00c9cebe4,
                0x850cc1b45f80150001a18a0c0bff34c579b236cdf3d80000,
                0xc4306001ac25698fceb7a0ac8085000ff0d2fc99300d9ec8]))
              (.leaf 519 (packHex 0 [
                0x200000,
                0x2f7620cb42ce8f9e08c0905604100108508020,
                0x3422c83ae675e4737000006c182000463b7daba0d369886])))
            (.node
              (.leaf 520 (packHex 0 [
                0x50000000000455a2e82bf,
                0x84c3e235de56a46181b22a36544d5448b100000000000000,
                0x2754ee2f0985e6ea7d1a3f611c10500693e921812c50f5dc,
                0x299d7ace0b00270004798c140042d5e16769b9b8abd80001,
                0x8440a00117ff760a8390a077808a00075642ec85812ce880]))
              (.leaf 521 (packHex 0 [
                0x100000000000000bcaa4e4572,
                0xf55f68a06de685004d4022c4848200048871d223dc308f6a])))))
        (.node
          (.node
            (.node
              (.leaf 522 (packHex 0 [
                0x40000000000006478,
                0xef45ed704543d6379c6310c13c00e5308a06ffc3b177ad4e,
                0x3c11771407404c000d7e0e08025f3666c029bb7276180003,
                0x2c4040012b1cb34c887c5e6c4084000339ae534758fcfc02]))
              (.leaf 523 (packHex 0 [
                0x100087,
                0xc71596dd87031b6005c00078628100055f20d7275bacba1e])))
            (.node
              (.leaf 524 (packHex 0 [
                0x400000,
                0x35848f1cae90ec3793682f70bc0c140650709040,
                0x1ff456321b8af234b800010c204003ee30456e93cc3cdd2]))
              (.leaf 525 (packHex 0 [
                0x780000000000ab6d8c0ab,
                0x772fedea02ddd21781a20e32844480e4b180000000000000,
                0x1b485112558c545818795661100f6805f7d12240bff314b7,
                0x157676bdd400258004288c200054c482b099b5cd5bc00001,
                0x70410001cd0e9dc7bc65c55d808f0005cae92c0ba76ee946]))))
          (.node
            (.node
              (.leaf 526 (packHex 0 [
                0x4000000000016adece7ee400200,
                0x1b588c79bc0c8f717281da40658100038b906ba2935f1d22]))
              (.leaf 527 (packHex 0 [
                0x380000000006fc5c5deedeb4bd2d7a01973fd81f2a247687,
                0x9ef74b0c0000000000013c3aa2066260a54262bac7761f02,
                0x37817f2b9414000000000000001778ff6743fd9e0f76e2bc,
                0x17011a004b41202013cf493d9c2c6cf177b0046000763182,
                0x46005b1f9d53e6ca2400005c880c003147cb0ed679a7e2,
                0xc02060018e83d9ed4806a77b808702a2ecfbaa7683d3d75c])))
            (.node
              (.leaf 528 (packHex 0 [
                0x300000,
                0x3d842bfb9aa48871a2e8fe2f2540c0e2146617fc685,
                0x8b00000000000017a508363c65bbd09392bd9110412f80d6,
                0x404a14000000000000014653323c110ed7f3c92f7612c11a,
                0x779c12240000000000000014ede3f6d73a0f1a965a2c15,
                0x81060042c6204047adb14c66d75705c2501900f400254638,
                0x70056a2d764037f3428ae0070000a663070089938260e0a8,
                0x9fff9000340002e62870027a79ca8fb628dffcc000067103,
                0x801fe1ef923ebf76436b00000e061c008cf0ea675faa2f46,
                0x1820e000f140f951c878251d008c00060fb2d2d756fda1f6]))
              (.leaf 529 0)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 530 (packHex 0 [
                0x300000000,
                0xd59c59d2bd59ae47a3f1bbb7540c0e21470180fc858a0,
                0x252e600a0949861bc2895d309608d403bf4c,
                0x910a01fa4e62713d010080406403d0009560e1c01390cb47,
                0x12f408c4d9800d0000ba0a18002c985628bf54bd52300000,
                0x7030c000767792a4bd72d24d008d00e803584404fef9596a]))
              (.leaf 531 (packHex 0 [
                0x60000000000005531a,
                0x5c724319f5bdee9938f0fa11cc0c0cbc90a0000000000000,
                0x8bfd4ab660304107d48aa0b808d0025d1101005a420157,
                0xee73dfe5a900230003b58c0c00b29404ca72bdfc34680002,
                0xe84060015626517186d3e76341060007a2cf8638a0173faa])))
            (.node
              (.leaf 532 (packHex 0 [
                0xc00000000000419a1a4d361be265c37afd38c0c8f016,
                0x421bc08a58216d87dca0e890e230f3003402040052207020,
                0x18edef49680d237d5400003c1830008ac675418c11c02f8]))
              (.leaf 533 (packHex 0 [
                0xc00000,
                0xeb7aa61e363dcf7cd7b51108a07c40305988100,
                0x2f6065d9a6558103180000ba20f00021165ebcb5d8bfda2]))))
          (.node
            (.node
              (.leaf 534 (packHex 0 [
                0xc0000000000abc0cdccc017a485d9ea187c9c0e1171b,
                0x7a276a225822cf36267a2b0780cf4cc03a02500067c07020,
                0x9fdac61242b2b44dc000044183000594eb248cd04b4902]))
              (.leaf 535 (packHex 0 [
                0x3000000000004201da6b1206cc717458cba1918,
                0x8219422ad74a0418d7998e4a3bf246cc5c01ac003c006020,
                0x1351b7f4e6141985a40000321830003f8d66b86867d4ce0])))
            (.node
              (.leaf 536 (packHex 0 [
                0x3000000000000003f0d9e6608b2856781,
                0xf1a708c07ec031ffc804001cf5de8fb937a8dafc00a0000c,
                0xc50400097fbce6ccc8e10f841030042126af53926c75cca]))
              (.leaf 537 (packHex 0 [
                0x200000,
                0x2db71bc6aae190737ac60610b40b5005a9749020,
                0x132d0b523e033f9e940000fe20200052f304603b2f07ac2])))))
        (.node
          (.node
            (.node
              (.leaf 538 (packHex 0 [
                0x100000000001a,
                0xf2bcfaf9a8b1fa443c3dd256c0d9141af626318a582002b1,
                0x22c379a28146d14003c0003a828400029ab5dbde426dc140]))
              (.leaf 539 (packHex 0 [
                0x5000000000003b7ca3,
                0x16381cc3b36ecdb4089184211021ce2ca080000000000000,
                0x51a586f0fb38348982ce660d40af803639100c036899d91,
                0x59956529ff801d0002b78c080034b3e1ca2d37ef46900001,
                0x14306000a71f6950dbdd805ec0850006ce9c63c3b44a7c3e])))
            (.node
              (.leaf 540 (packHex 0 [
                0x60000000000000061a010f25eda2b6ed5,
                0x97c70800700028bf880800110317f118ed7b6e4c0094000a,
                0x84508001f4acba871438df55410700032c62dfb3c0d317c6]))
              (.leaf 541 0x30004a6f071c4c5bef32a)))
          (.node
            (.node
              (.leaf 542 (packHex 0 [
                0x2763ccb84e679647d856a03c02780072b87020,
                0x131b00e4947200492c00004618200022293f1492caa5d94]))
              (.leaf 543 (packHex 0 [
                0x30000000000002ff16e3c2656190c666c,
                0x7e7b10c13bc0e4d8ca0406009ceacaf4d5586770012c0021,
                0x386020015df97125a6577d6441030003502409f31309857c])))
            (.node
              (.leaf 544 (packHex 0 [
                0xa0000000000002a68d,
                0xe42dd4945e3049e129b11214600f16aca100000000000000,
                0x41bf2f888e2594b024554a0a0077001c6e0e1800c1dc3f7,
                0xcee1a4c3e480158001ac8a1801a1396ef94dabfb3be80000,
                0xc830c001cccfeef938c58dd6408b00024129fa9f10bf99ca]))
              (.leaf 545 (packHex 0 [
                0x5000000000000183ad,
                0x1e792423bfe93b1909f0ea10500a6a409080000000000000,
                0x23dee7f8fea6f6b0659960900638015220e0c0057786bc,
                0xa0c6535fb580130001570a0c014fe806ead4f6acfcc80000,
                0xac30600080803959ffb4d665c0850002fd4c1c3629ead6fc])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 546 (packHex 0 [
                0xc000000000030aaf5a6c1708768e56393621e2783,
                0x1a829f6c941400000000000001b2b83d86979c086a7717c4,
                0x1c01750077fb202027e361c268e6e914c870057000ab8181,
                0x8019f4c4e468331028eb00007a880c005d4b0cf646a7e196,
                0x48206000867b4c5d131a7c5d408600049a5356fc3a18f4f8]))
              (.leaf 547 (packHex 0 [
                0xbc17c37c,
                0x23d52047ab2b02501a6005d7638100032707527df86510e8])))
            (.node
              (.leaf 548 (packHex 0 [
                0x490489122f1bc15421a2204202d40090747060,
                0x11d02c48a4b066f51400005018500020297817ca4c9dc4c]))
              (.leaf 549 (packHex 0 [
                0x600000,
                0x13e5725853977d6db4689b7991541b6818bcc4a060,
                0x585cd3f465395bba8000021420600039f75e69004242e16]))))
          (.node
            (.node
              (.leaf 550 (packHex 0 [
                0x200000,
                0xbf87aa741f0599a4484fd06a056801a7b08020,
                0xa6c85bac1e7acc0a40000881820005c3a1b49d6f2ce01c]))
              (.leaf 551 (packHex 0 [
                0x80000000000000,
                0x2453d2418477162f0c0cc6e14813e809249920c7d75f9199,
                0xb997e139c8802d8005b70c08004a078467c5217f0d980001,
                0xc8404001a226df3d2f7452e800840003b55e82089526d0c8])))
            (.node
              (.leaf 552 (packHex 0 [
                0x5000000000001339f9,
                0xe9d393bee1185bce318d1125a141cb85090000000000001,
                0xb364d920591d573a27229770da0ec808d8d4910000000000,
                0x4c572fcae772820889d3f20e40be803e44101d597ab,
                0xe22f5f4e9669ab80e8099001b631c3007c700f5e80e167ff,
                0xa7003e0006061828013a6239887c7d5e8760019000153143,
                0x1b34100fd95b6ddd900000250614006f9b098970a569af,
                0x7020c003d145108c163c1c82c08a001202090392f4d00836]))
              (.leaf 553 (packHex 0 [
                0x1007ab,
                0x3bcf6217eb9876a008a000eae3010003a4437fe740251622])))))
        (.node
          (.node
            (.node
              (.leaf 554 (packHex 0 [
                0x2001a2,
                0x117629979ea997a00560006c028300077fe0724bfd93cf7e]))
              (.leaf 555 (packHex 0 [
                0x50,
                0x71635419814031d148501230de0f10091e74,
                0x909332ee06a388e7e029ec408805d8012fd8e0c00a700951,
                0x349fb18f87801200013c0a0c004b340283f515d21f580000,
                0xa43060009fde1ad6856d983c40850003def3c5d673660842])))
            (.node
              (.leaf 556 (packHex 0 [
                0x10000000000000071ad5d10f7,
                0xf61660ef1b6784503ec01894840200110dd564489d1d4138]))
              (.leaf 557 (packHex 0 [
                0x8000000000001a9f2,
                0xe6b44b3d679bfc00b38314619fc16a164a0d94b4a89edf4b,
                0xb233abdc08805d8012f60e1400ca50e9a48041374a180003,
                0xf8408001ba07b949e528074581080009b8253da1826c18e2]))))
          (.node
            (.node
              (.leaf 558 (packHex 0 [
                0x80000000000000,
                0x2129ace6448d47e1d7f3d661401308087c8120c12d79c4e4,
                0xe67ffdc309002c0005670c08008abc1fdc7233b99cd80001,
                0xb84040033ae0dbddb03f38164084000354afa85421791a52]))
              (.leaf 559 (packHex 0 [
                0x200000,
                0x338ac3945aec67ea031af550ee10980ab9c89020,
                0xfae6b0e774da6df9a400015c2020008eb99dce323bac76e])))
            (.node
              (.leaf 560 (packHex 0 [
                0x9000000000001765cda5d12245fb1fc4f7b9,
                0x71741f0c1e6e60a1000000000000007f2733a4f03f902e95,
                0xc36216c17080baa8121c0000000000000040ea90f0e3f9a,
                0x1b76c505c16811100478e203045abe061a4867647e1d0065,
                0xdb7182801e8b44474663c4323d00250002a11428008c7,
                0xe04392502b9d5f0000408814002f4bd9a735fd8560700000,
                0x6030a000120a7013b032729e0089000264567ecb6826d72c]))
              (.leaf 561 (packHex 0 [
                0x3000000000000507863e136ef5dd7674b,
                0x31850f010f40b1c5890400d8fd96dc0be4861708010c001c,
                0x46020010d49e47d99cc0f3cc103000240a7041a5b89e9ce]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 562 (packHex 0 [
                0x200000,
                0x3e1d7144e25962ea7355c970ba0be80629bc9020,
                0x55a08ba093a089807c0001082020010073c52fe2b900b6a]))
              (.leaf 563 (packHex 0 [
                0x1000000000008b98d8a44a515de487bf3c639c0d,
                0x9111a8e253a1e5830000000000000006bf39159bd8515fa1,
                0xc80b06404fc01726880400471345d178866882d000780007,
                0x3050400043a01a8effa80c6381040002202ee0f95652ddc4])))
            (.node
              (.leaf 564 (packHex 0 [
                0x240000000000fc15400d057c2b02aaa8ad3c3c0d90,
                0xe1a3424687a58800000000000020fa8bd595bc8c92a8e7d7,
                0xe10fe12580caa8ca0e0000000000000080e92e1f22863883,
                0xd28b1a0f00cd804681101866674f7c896a86ef01c80e008f,
                0x18871c28053faae1b40e1c38e2b0032000444142800332,
                0x6e79ced51e88f600005e881400cd15e0f9e46fe7ee000000,
                0x8430a000dcff0f3de689c41380890004623f86701c41e8e4]))
              (.leaf 565 (packHex 0 [
                0x30000000000000000ce782084,
                0xf571948b57a082b02040081b8408000304f0abad49298ee2]))))
          (.node
            (.node
              (.leaf 566 (packHex 0 [
                0x200000,
                0x8b0a2eb241b498e12f70db09208800385949020,
                0x1a61ad5adf3162dc0000c8202000cb7c3bcd119ed2282]))
              (.leaf 567 (packHex 0 [
                0x5000000000000194d5,
                0x84776e4625a6a512c030ee10c40ae8109080000000000000,
                0x28bf61933a846f155cd060900658015e60e0c0065262ff,
                0xecacc2cd5b001300015f8a0c002897daf810269ad5f00000,
                0xb03060008a91b9eb53588cf5408500026417d8890c324452])))
            (.node
              (.leaf 568 (packHex 0 [
                0x4000000,
                0x48dfa9dcb9ec8cbe3a7a478138cb11a212d37250700,
                0x302eab27a735547b832a7ed0b40b6005b6fc9,
                0xc00000000000000055db90b07b8e7cd39b55e0a0075801b,
                0xc18e1418e0c50b734646122bd00258004360c10002301480,
                0x244a3bc346000c0000a38a10000ef63ef596632ccd680000,
                0xc43080004eba77b51830f6ed8108001407717ba39cff77b6]))
              (.leaf 569 (packHex 0 [
                0x10000000000036ca98ce71cc7,
                0x58d38e938f9b8c310a411175a502001f8afdea2d0b845a7c])))))
        (.node
          (.node
            (.node
              (.leaf 570 (packHex 0 [
                0x2000000000,
                0x69d40965939f746a211c0aed140e11b1c0428b5c658700,
                0x1447b340451ea920d6daa0730f211100b38a89,
                0xc000000000000025e380c32f5e621b086f6fe0cc0a60031,
                0x7d101429f3e88b4f46b92852d00328006d20c1001081cd13,
                0x15b59046e2800f0000f08a10001793a3625a2ad003a80001,
                0x83080083e6a85bd74ba7cb3010800035b7b10850a8708ea]))
              (.leaf 571 0x55ec4f6373ca3f206))
            (.node
              (.leaf 572 (packHex 0 [
                0x700000,
                0x2fe26088a5509ca1df9dc12c28b60f140e806050c0,
                0x111c77078c55bedb001148f0920874037d64,
                0x9153b737d49d0f6f589aa1007404c000d6f8e20013229371,
                0x6c4d00cff2801500019d8a2001f3fa465d665880e5800001,
                0x8c4100069c01a7497f732ed9c10f00046d9fbdf828394a4c]))
              (.leaf 573 (packHex 0 [
                0x1c00000000004f142f62e412f,
                0x75ea10ff0ac540c8f316961c6cac58600000000000002751,
                0x17a184d54ead0e9014b0bc0bf406369090a0000000000000,
                0x2f2d955cc8e8e780132060900650015ba8e10015cb2791,
                0x46f9ae79af001a80025f8c0c0032ce281f7102756ba80002,
                0x104080040b9a0b13f3bdafd6810700021967bfcc4814eb76]))))
          (.node
            (.node
              (.leaf 574 (packHex 0 [
                0xc00000000000050c0b1232ce608a116d602962142,
                0x6f81bfff941400000000000000148d610517fb2360146d74,
                0x180130005585202016ffdbd2d06dc9028ef004a000829181,
                0x8002926fec64bc7460ec000063880c00577a895b3c737e5f,
                0xa820600081fe17494de310a4408600043b8a4d89ab334f52]))
              (.leaf 575 (packHex 0 [
                0x300000,
                0x3212b55505db21f5ce841df14c0c8f116661c0a5e5,
                0x8b0000000000008e5e06f8a5efef7c16ee552311614a80f6,
                0xef8a140000000000000202717d785353c8ba5e2cca140130,
                0x8087e99224000000000000000da6a013fe0da54d58c17c17,
                0x119004ace2040ce2f70c5feb6cba8c6801a010200292c38,
                0x700fd6b82a14887162bf00076000b54307000f1c2c534f35,
                0xa47162003600031e287002b97e58b51387c500000006d103,
                0x800e393287ec9364401100000f061800140015da4a0fdbdc,
                0xc020e0027841f4434d6a88ce408c001e95d3c54f3f965fb8])))
            (.node
              (.leaf 576 0)
              (.leaf 577 (packHex 0 [
                0x300000000,
                0x9aaefb410d86a01b006bda9d6c0c8f216701c1f2a58a0,
                0x214e80216b12ace23c6721b0a009880441d4,
                0x91094a58c7224f5708fea1c068040800a4f8e1c00ac9d905,
                0x47741accb7800d8000c78a1c004e7766d64ae69501680000,
                0x7830e003368a33d69f67734ec08c0003d6c0a5691e56a58e])))))))

/-- Kernel-checked Algorithm 1 certificate for `514 ≤ b ≤ 577`. -/
theorem certChunk_008_ok : ∃ node : CertNode, verifyNode node 514 577 = true :=
  ⟨certChunk_008, by decide⟩

private def certChunk_009 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 578 (packHex 0 [
                0x600000000000023aef,
                0xbd2b7ec579d46f89a3d10a138c0e14c8a0a0000000000000,
                0x175d55ef2d16c86c4f2eb60c0098802af5901006b6bcd9d,
                0x53f12be54480250004180c0c00eeac4ec523a56edcd80003,
                0x1c4060022064e7f1f46f0fa74106000378318bbcbf7663d8]))
              (.leaf 579 (packHex 0 [
                0x1c000000000049296ada51c38,
                0x1814c1f6c8fdc0c8f416ba1cb8de5860000000000000669b,
                0x6aeec7bb73209dd5e0f0bc0c0406447090a0000000000000,
                0x2046dd7a59134c76651e60900658015e18e10015aded7a,
                0x46f3ad5b38001a8002630a100076da74f942782fd5d80002,
                0x144080027f7fb51fd2d75b398107000f19a527f26cba1a76])))
            (.node
              (.leaf 580 (packHex 0 [
                0x700000,
                0x14f91b1e24470cec4dc46b3238b70f340eb44c50c0,
                0x6298eebbc6a70761bc788709208840387cc,
                0x814d7aa7ba7607eb6e9210407404c000d8f8e2408bcf63b0,
                0x4dd4c88b9b00150001a08a2000fafa7e7ad3a44d8c100001,
                0x904100007521f5b013d5a407410f00023ed210a3b84ca60a]))
              (.leaf 581 (packHex 0 [
                0x300bf0,
                0x7d3cb42a91859680068000918285001261df296efd431136]))))
          (.node
            (.node
              (.leaf 582 (packHex 0 [
                0x2000000000,
                0x97e373fbf4616d7c1a5b7dd411c0e11e1c6e29b63258700,
                0x712a9a6a7654ecbb859ff16f0f411440b75249,
                0xc000000000000002b1f90e9032cf247a0cd5e0d00a80032,
                0x5b1014675872598cf108d697700330006ea0c1000f54c1c2,
                0x10e64bce49800f8000f30a100008481d55319832a3180001,
                0x83080019173c7524bee665e810800068cc08fd063173dec]))
              (.leaf 583 (packHex 0 [
                0x2648df6b455fc5767744a048033400b1b87020,
                0x14b2c139e060df9b14000058182000442c77ff26975c86c])))
            (.node
              (.leaf 584 (packHex 0 [
                0x800,
                0xad7fd66ab30dbb3ba136aaf9f19c23f826e464a,
                0xe00000000000005bddd20e2e08ad7c88c105a16c17200bc,
                0x61218000000000000000dacfaae52c4b3112067a41400ee,
                0x38d01c2804a76d5525eb7126612004c000895182001ce5,
                0x4dbcc05dfe38d90000a58810011336dc0c6a49a35b000000,
                0xc830800214460281dbcdee79c10800080a0fa43e149f071e]))
              (.leaf 585 (packHex 0 [
                0x400000000000393cfdf92d72cb257e74a,
                0x720f1681dd41c7748a060000000000000005d8edca0d5799,
                0xe5032e8209406780167a0e0800680b407e1287389d880004,
                0x6c404005440f1c02d62cfa9e8104001018c099e2619c92b0])))))
        (.node
          (.node
            (.node
              (.leaf 586 (packHex 0 [
                0x1000000000001109763f5f637,
                0xa238da6416d68d7131a15807a5020003e975baf1c93c7512]))
              (.leaf 587 (packHex 0 [
                0x30000000000015704038f949e6d172212cf3b1a,
                0x224b4283a58a04820abb102ced46f2128c01c40041e86020,
                0x90b0a0d5b21c74b800000361830002e0ebea1649eae676])))
            (.node
              (.leaf 588 (packHex 0 [
                0x240000000000c7f6952ff51290ccc452f800ec0d91,
                0x51b16267cfa5880000000000003528dffbd103233c9e8bec,
                0x8310412e40d4c1490e000000000000005d5758914b1f1ad0,
                0x2538ba0f40d28049811019f01d9df40bcaab02dff00e0093,
                0x19651c280960dd640c71f61e8a3003300046314280e274,
                0x7cc4b615018bdd000060881401a060fd56db3ff6b1c80000,
                0x8430800026a5665e1221a92bc08900162217ea6ce423fe9a]))
              (.leaf 589 (packHex 0 [
                0x180000000000562af21df5fa7,
                0x9183f17666718de13e016f9a4503001d9fea77008b80ad62]))))
          (.node
            (.node
              (.leaf 590 (packHex 0 [
                0x2800000000008d60bd43a,
                0x1f131ea2f31784ae81a1fa2fb83e4be0b080000000000000,
                0x61ed2dc28a4a9ae20deeba1080eb005828900c06e9e08ad,
                0xa6522f22f000240003e60c08001e748012d37c0d80b00001,
                0x6030400063e20e92f8b192fbc08500032fcfb9d1ad0c27e8]))
              (.leaf 591 (packHex 0 [
                0x3000000000000005404dec7ff54088317,
                0xa4590920874037d9c80400487a70e075db8f4f5c00a8000c,
                0xe85040011f99fde2f04ef03ec10300051c436d06bf452de2])))
            (.node
              (.leaf 592 (packHex 0 [
                0x9000000000002d5976cfe241bbca00894d09,
                0x3180207420c574a1000000000000006920af88b7eb6fd684,
                0x4f47a17817f00c728921c000000000000001d62c04c7cc43,
                0x2737d14cc17011b004ba520305dfb120cbb720756f230068,
                0xe5d18280079875576f7bb914db00260002ba1428012dc,
                0x5ac835152155160000420814002f9ad024159fc08ae80000,
                0x6430c01e8fd285c15df21c47c089000fac441d50c363ef0e]))
              (.leaf 593 (packHex 0 [
                0x203fcb,
                0xd2d8b942a01e410008e000f3a3030005c78427ace3774418]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 594 (packHex 0 [
                0x300000000000612126b0e469657a92a91,
                0x280d14a1a54171ef4a04247a9234c191e8b6f1f40168002d,
                0x886020008b86a7cf335be57601030003e54b046640a85802]))
              (.leaf 595 (packHex 0 [
                0x40000000000001f8f,
                0x1025fed3a902324679a710212a00cfca090669b6c8d13189,
                0x3e80f91c070048800c778e08002b0acd50f0464655380002,
                0xfc4040024d2882a8e83c9b1540840004709bdfbe1dbb28c4])))
            (.node
              (.leaf 596 (packHex 0 [
                0x200024,
                0xcc1c0f48b82cab000480005022830008d22699b5878f8066]))
              (.leaf 597 (packHex 0 [
                0x301978,
                0xde7eca7c7c2dc6a0082000d1e305000310560564d2c92730]))))
          (.node
            (.node
              (.leaf 598 (packHex 0 [
                0x300000000000356a8a03311fa87988c7673fd18,
                0x20a8211af4a040ac278c8dda452f6440801a00039d06020,
                0xa9a35d2ccb0940bb4000032183000292146197f96c2b44]))
              (.leaf 599 (packHex 0 [
                0x8c73f213,
                0x6a659ee4575501c012000315a38100055e0642395c30c88e])))
            (.node
              (.leaf 600 (packHex 0 [
                0x50000000000011f88d,
                0x33117a0dfef23bb72058dd13c816ca825090000000000002,
                0x9661cfef9dd2761d8a7ee190e40fd009e314910000000000,
                0x16015bdc63d7bcc2b65a5660ec0ca0044a0101d5d99e,
                0xfdf4ab97a72baa80f80a1001dc51c300988da31322dacdc3,
                0x100040000675182801239dd53230d83d1e70019000166142,
                0x8007e1a34fd89fee41af00002686140008a1e04422d76df0,
                0xc820a001b42f096907df16aac08a0008f1dae8f7c1cdd038]))
              (.leaf 601 0x1000226fecbcddcf40172))))
        (.node
          (.node
            (.node
              (.leaf 602 (packHex 0 [
                0xc000000000000a75d3811fa5c14305174e6ae2683,
                0x27a76941400000000000000bdf3ef54463b967633017c,
                0x1b816a007224202030ea0f940e8f394d4080055000a44181,
                0x8008386d250c01c72877000076080c000fd3fadc1eba427c,
                0xd82060001ec8d6a8ed041abd808600032c8c71fa95d1d98a]))
              (.leaf 603 (packHex 0 [
                0x2000000000008e021459bd2d8a326f06a84a4,
                0x8e01436179e0c50300000000000000059f08335004038ed7,
                0xa503056040c01068c70400335fabcefaf468198c00680005,
                0xb0504000c11ccd5f83d6d0f64104000927a8f951ed7b079e])))
            (.node
              (.leaf 604 (packHex 0 [
                0x10000000000014530b348ee3f,
                0xbdb9fab872868a80d760bff5650200031f70716aa21cf65c]))
              (.leaf 605 (packHex 0 [
                0x9000000000001341c0b6da024934133f2,
                0xf98713217c81385f4a0c07fee3e45d243ba6274401500028,
                0xa060a002eb684848f4f3b326c10900020361eef6440ee0de]))))
          (.node
            (.node
              (.leaf 606 (packHex 0 [
                0x200000,
                0x12236e81a673b6ae8bd8c507406180204a08020,
                0xff8926822680d3aa4000096182000d6af847b8b172b39c]))
              (.leaf 607 (packHex 0 [
                0x10030e,
                0xa1c56d5f2386f6a00680009422810002d5d0c3a08f684c94])))
            (.node
              (.leaf 608 (packHex 0 [
                0xa000000000000adf48,
                0xba2cb2a1999678d4ea3128168411d3a8a100000000000000,
                0x9a129d50ad387f1fece820ac08080205e0e180130afb95,
                0xe9ef59eac180170001d60a18001652d36d09a0a907780000,
                0xd430c001bcff0cbaa7ba75a4c08b0007e3e5ea2beafb522a]))
              (.leaf 609 (packHex 0 [
                0x30000000000001b9f98123068f78270d7,
                0xc82d0fe12600cb2a89040217c38371487fdd2f94011c001e,
                0x7c6020003c2afeae4d7f2979c10300029429b0f596d0517a])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 610 (packHex 0 [
                0x1000000000012,
                0x4d2020e3515fbe3f33df0620c0e1171b7c276f645820014a,
                0x9dcff8fc6155014003c0003ae284000653f3e05a10c07a34]))
              (.leaf 611 (packHex 0 [
                0x300000000000003a602cff8f36adb64c5,
                0xb42b0aa0a7404f6d8904037fa9728dc27db16b5c00c40010,
                0x4c50400063c6761873acc900810300021cf3f5c90cfbe0b6])))
            (.node
              (.leaf 612 (packHex 0 [
                0x500000000000025239,
                0xb845ef83b7204a71adf0fa11e40c28c09080000000000000,
                0x60ca13142ec434f973ebe09406b0017d40e0c00281fd5d,
                0x19e8fe8c0380140001758a0c0029986d65603e4237a00000,
                0xb43060026b7dda230e6485c1408500028f22b135b0adf170]))
              (.leaf 613 0x4000bf40e9c1efa9d5f0e)))
          (.node
            (.node
              (.leaf 614 (packHex 0 [
                0x100542,
                0xa61e757620a406007a000be030100036c3fc072aa630a46]))
              (.leaf 615 (packHex 0 [
                0x800,
                0x2d510a3446231a7d78e65289d1581bdc1967bca,
                0xe000000000000049fc1b0f5f9d916b2d488861381278081,
                0x6592180000000000000004d7baac8bd3eaa8e08acc1180c4,
                0x29311c2810a6bdbf06be6c6d6a8004100068e182001cfa,
                0xb9833d0c5cf7ba000085881000ab07f3d9686e26e8a00000,
                0xa830a0022867777f0891bfe2008800030f1f4dd0cfbc8ef6])))
            (.node
              (.leaf 616 (packHex 0 [
                0x400000000000038b9,
                0x7344f64cfd1643747b7311614c00f8f8ca0622f85b1f2f35,
                0xd3a4fb3407804e800e420e08004fcaddb9e465c4d5380003,
                0x44404001180b8d05f5d6143a40840004663bb124a1df6a1c]))
              (.leaf 617 (packHex 0 [
                0x10000000000000004898525e4,
                0x73903a53d5b5839030200fcba40200094f7c532e536f138c])))))
        (.node
          (.node
            (.node
              (.leaf 618 (packHex 0 [
                0x80000000000000,
                0x484f70cb1e980e62f5796ea16c16d00b7e8920c14af56921,
                0x6a181b48e800320006c10c08008973facbcbe00b16900001,
                0xfc404000a842c42e4f7331e600840004a0e7c885f6dea592]))
              (.leaf 619 (packHex 0 [
                0x800000000000035e8f001c11,
                0xef7b2cb7c38b876083a0549404810019d2acb16c37dfd542])))
            (.node
              (.leaf 620 (packHex 0 [
                0x3800000000000249793111,
                0x3f27ddc1d90fef089d0c420a459c506000000000000002cb,
                0x66a9264f0b9ef985115080071402978080a0000000000000,
                0x210ef9b1d12d5b0c10786068041000a768e10006ed828b,
                0x797abfdc8380128001518a10006d4acc320efda3e8600001,
                0x543080045dd9022f002e8b1b81070003c2c334a9658dfe02]))
              (.leaf 621 (packHex 0 [
                0x780000000005a81d94b31,
                0x98a4b61d2b73226781e26e3fd8653778b180000000000002,
                0x7e948f40322762f0b245bbe1381280081c392241ab15de04,
                0x3e3c668d8e802b0005328c2001bcf639d40bcf3411f80001,
                0xa84100026e31955c3222ce2b408f0004d64b6cb7b9c085b6]))))
          (.node
            (.node
              (.leaf 622 (packHex 0 [
                0x1000a1,
                0x58e3e8d098cf74004000040a28100040bc7826bfec80012]))
              (.leaf 623 (packHex 0 [
                0xc000000000000a2a5b193d33dfd4bc85a4ef62382,
                0xaa0208739414000000000000002fc48a94d5df428f57ab0c,
                0x1981470060ae20200be17de1817240a1a7b004e0008fa181,
                0x800aedb01dddd11e651900006a880c0052cc3555bbc99ffa,
                0xe82060003cce955133121c0f0086000229b1ba3116419aba])))
            (.node
              (.leaf 624 (packHex 0 [
                0x30000000000084b7283e61,
                0x1f319a54f0e1065c0d101188220925c58b000000000000f5,
                0x724375af8af24a6bf96cf7126166811af5ca140000000000,
                0x390018c14b9e9c1ea3760861501480099a29224000000,
                0x5cdab66f480cd48f15a88c18012c00536a204000,
                0xe180385564bcbc6ce1c181b0112002d4a38,
                0x701cd097744e1bf936562007c000c4a307005b684f342d70,
                0x6cb3f200380003562860015b0d35598e0d65c1a000073103,
                0xcf2417905115fc98700000f861c007d04e626f5c13db4,
                0x20e0048ab632ad89369ede408c000366bf1751511a533a]))
              (.leaf 625 0)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 626 (packHex 0 [
                0x300000000,
                0x12f7c21ddac228a910574061b1c0d102188c20a8a058a0,
                0x7decec30b17be25d68201990a80a4404cfb4,
                0x9106b8b19e3e385c2da7e6806c044800b570e1c00dc68fb3,
                0x95784d160d800e0000d58a1c00a3d3fed64e1b275bb00000,
                0x7c30c0005f5c793fbbefac5d408c0008f584e6ab02852ca2]))
              (.leaf 627 (packHex 0 [
                0x600000000000062cee,
                0x81b6349a4d2144c1d6f11c15601059e0a0a0000000000000,
                0x361274b6278976f3d1618a0cc0a400308c10101d6c65217,
                0xdbe721596700270004810c0c007bc56570820c0650580003,
                0x54406002b2bf4efed91628e74106000510377efb1fe83efe])))
            (.node
              (.leaf 628 (packHex 0 [
                0x10fb9350b,
                0xc6533c8d0c2101f0146003c903820002b7049ea96fcf7e56]))
              (.leaf 629 (packHex 0 [
                0xc00000,
                0x321d7a526840ee3e45f573d09c09500419408100,
                0xffcd12fa83c4705e9c0000d620f00865139f81325a9931e]))))
          (.node
            (.node
              (.leaf 630 (packHex 0 [
                0x380000,
                0x3cb1f3b65653bf7814257a7789e0c600a70065060,
                0x57bafa50ceb99885ca7771082072002a068,
                0x80a586c7130fac6d7ff2a04068041800a930e100099627ca,
                0x70d0ac07f100128001548a100005163410223a6221580001,
                0x54308001a106f0f799ef3f298107000539e36b05e1509448]))
              (.leaf 631 0x2df5871ec38609394))
            (.node
              (.leaf 632 (packHex 0 [
                0x28000000000b6ea110067,
                0xda00072ce479594a81d26c3f78643ac4b080000000000000,
                0x286181f41e1acbef6e35bfe1381268080ad100c0efa7eac8,
                0x4f20bbba16002a8005298c0800a013c0731289bc19080001,
                0xa840400111cc6b054622973540850028c620524ac2ef8bfe]))
              (.leaf 633 (packHex 0 [
                0x200000,
                0xf79cc46f316d3d88eb5c36f0e20f8009933c9020,
                0x11fc82d3b59ccdd8bc0001462020006433f1306b689ea10])))))
        (.node
          (.node
            (.node
              (.leaf 634 0x10014be8aa3aef5218d08)
              (.leaf 635 (packHex 0 [
                0x800,
                0x2e6ee170674ea827d094d79e715e1c7c1a5f24a,
                0xe00000000000003976f9c17c96de174646ac213c12d8085,
                0x9a901800000000000000093f6c0e90025ab56a26541200c7,
                0x2a4d1c2807640cc9454d0d4f45b00420006b2182000977,
                0x61f9da3e16b5cb00008788100092c75f8edd8b9b7d080000,
                0xa830a0035211c12961681a9cc0880008a1b75ff4ca66309a])))
            (.node
              (.leaf 636 (packHex 0 [
                0x180000000000391654e09e9e111cfe5d020a0c0d90e1a,
                0x3c247c20584304c15c89e1597e260a6038023c0061987060,
                0x6821cbaaafc1fa189c0000401860005c8580d7e009b919a]))
              (.leaf 637 (packHex 0 [
                0x304688,
                0x9ef129d83f7f0a600a20012da304000219ec5449baf74f72]))))
          (.node
            (.node
              (.leaf 638 (packHex 0 [
                0x40000000000068a412498217da845e0da,
                0x8c9719c23d0269b94a060000000000000007814490c64512,
                0x818c551e0a0076801c258e080052252506ced19d7af00005,
                0x20404001ef1cc9f3ce5b68478104000bcb4bfe0af7b4a2ce]))
              (.leaf 639 (packHex 0 [
                0x200000,
                0x1e9204729b3102479e8f2b06204d80161bc8020,
                0xedb472801fb90de8400007c1820002b68b65c68f9b1b98])))
            (.node
              (.leaf 640 (packHex 0 [
                0x6000000000000f46bd1758dbed93a396c,
                0x21dd1401948159dcca080ae4617309b55be989ec0160002b,
                0x5860600183bff5d6860030294106007a61db786ef6c1e066]))
              (.leaf 641 0x100048deec64343f39a5e))))))

/-- Kernel-checked Algorithm 1 certificate for `578 ≤ b ≤ 641`. -/
theorem certChunk_009_ok : ∃ node : CertNode, verifyNode node 578 641 = true :=
  ⟨certChunk_009, by decide⟩

end Papers.arxiv_2406_06191

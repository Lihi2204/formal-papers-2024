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
# Algorithm 1 Kernel-Checked Certificate Part 31 (`7490 ≤ b ≤ 7809`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`7490 ≤ b ≤ 7809`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_117 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7490 (packHex 0 [
                0xc0000000000000071e898b6b14,
                0x627471a62640b500392b0c0800e81dc0b0bb8e7a79b00007,
                0x2c3040008cda00dd279a0a6740830004890b18dc735374b2]))
              (.leaf 7491 (packHex 0 [
                0x400000000000000288d9c90800d0e4b4c3f7e056c01aa,
                0x806020006feafcf396b04592c102000d230541e3dd64d506])))
            (.node
              (.leaf 7492 0x2e220692b1a7a1cbe)
              (.leaf 7493 (packHex 0 [
                0x180000000000017089c6997d2,
                0xcf444d85ff4b88e0aba0838e2383000a39e88e072930fd24]))))
          (.node
            (.node
              (.leaf 7494 (packHex 0 [
                0x20,
                0x2d20ee86d95f380e040008b820100088db5f6d3236cdfa0]))
              (.leaf 7495 0x2108ee205bc7ecb8a))
            (.node
              (.leaf 7496 (packHex 0 [
                0x400000000000000033329467b322f5e7d8372039c00d8,
                0x705020011be79758a74b0991c102000683638a5f04917cd2]))
              (.leaf 7497 (packHex 0 [
                0x4d4c8cd522bcaf174ad380298007d,
                0x8c5020000f57ea37028552c041020005bf602ed3c168c7d4])))))
        (.node
          (.node
            (.node
              (.leaf 7498 0xbb5d84d8a9cf8cdd4)
              (.leaf 7499 0x59e4c56a7bf84def2))
            (.node
              (.leaf 7500 (packHex 0 [
                0x200000000000000a3acec7,
                0x1560da987674457045201cecc3020003faf4ce78cd331b46]))
              (.leaf 7501 0x100025b8e4531e00253bc)))
          (.node
            (.node
              (.leaf 7502 (packHex 0 [
                0x20,
                0x4794c0199efea6a5980000e0220100038461a4ea3eeb8ce0]))
              (.leaf 7503 (packHex 0 [
                0x60000000000004c51d7b76610bfa5,
                0x9a7d5dce1ac1cd810f7a0e080112c34d14f5c58220480014,
                0x44404001866f3f582bffb4a000830006493a7f9b5b4453a8])))
            (.node
              (.leaf 7504 (packHex 0 [
                0xc00000000000000570350f7ab2,
                0xe599026e16c0bb803c918c08005beef1a0a833adaac80007,
                0x7430400069048b33093cdd9f408300060d061221180144e6]))
              (.leaf 7505 (packHex 0 [
                0x200000,
                0x7771a1deb944e98ddc1a729113417f013bd207020,
                0x1647d5352a0b86f08c00017e1820003a4fda997d3319a06]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7506 0x21ac7c523a291ac96)
              (.leaf 7507 0x6e84f68cb853016b4))
            (.node
              (.leaf 7508 (packHex 0 [
                0x100000000000022c03742c78a,
                0xb5dee9f649508930b3808dc543820003f1ac8d27d7ef09b8]))
              (.leaf 7509 0x2009d635f3c70537eda06)))
          (.node
            (.node
              (.leaf 7510 (packHex 0 [
                0x80000000000005,
                0x1ac94a50ab34e058da4bcba16816780b3158e0c1c4bbe4b2,
                0x7480056cd5802e8005f70a080069c31fc787dee882700001,
                0x943040002395c1250d344d6040840002f6f8372317f56158]))
              (.leaf 7511 (packHex 0 [
                0x1c00000000000508a76b354d9475a303f055844,
                0x4851303bfa91c3000000000000000e845f0974135c1f172f,
                0x1981740077561828608e53102be4ce59887006a000ed7142,
                0xf463251878dadbea20000ec061000345ede58a5bb1507,
                0xa82080053c5543544244f8fe4087001171e66b0f59cdc626])))
            (.node
              (.leaf 7512 (packHex 0 [
                0x80000000000001,
                0x77562545fe7e69644dd46721981ae00f12c8e0c95c390f07,
                0xc89647fb9600350007758a08002f9dbcc63fa6d326880001,
                0xd83040005cecca85c3555dc1c08400033e420d3aead86cba]))
              (.leaf 7513 (packHex 0 [
                0x20,
                0x7d59df086a6ab7c40003e2201000638c5caf0ccd5129e])))))
        (.node
          (.node
            (.node
              (.leaf 7514 (packHex 0 [
                0xa00000000000196ffb50f04e308b48,
                0x85c564e30c4290445be901000000000000000616c351b78d,
                0xec0b8538f0c0a780321a8c0c01fd78b5c8441a538de80012,
                0x5c4060014bcc6263c208b5d80105000253141c0ba17b1f7c]))
              (.leaf 7515 (packHex 0 [
                0x20,
                0x2383735a60d372227c00039c18100068730847f84476d78])))
            (.node
              (.leaf 7516 0x474d9e7332677147c)
              (.leaf 7517 (packHex 0 [
                0x203139,
                0x97b6ea6c4fc384a00b800174e2830004cf0ec1d4f13a3832]))))
          (.node
            (.node
              (.leaf 7518 (packHex 0 [
                0x200000,
                0x9c192126f2e37eed5bf385eff1be28342ed0ec8020,
                0x128191e3271356218c00024c18200077e07fed230daba8e]))
              (.leaf 7519 0x51fa62e26fe3bdc68))
            (.node
              (.leaf 7520 (packHex 0 [
                0x60000000005d602fbdd3ad8eea18f1dc6,
                0xfbcb22e36f84edc588081b44d7f24f001896827c02200059,
                0x985060011eeecb9651782a448106000f8ed819f5209629d2]))
              (.leaf 7521 (packHex 0 [
                0x800000000000099702f6dd7d,
                0xd0803d4c879d880094406701c38100033377a9da14af6392])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7522 (packHex 0 [
                0x20000000000000038e143e,
                0xda3652b2f5f90d303800146783020002e34b842d7c2e8936]))
              (.leaf 7523 0x81c5659be6af06518))
            (.node
              (.leaf 7524 (packHex 0 [
                0x200000,
                0x3e2ca45b649d5f8dd1a54764516c1e381d17348020,
                0xf2cd409a4b53de8f40001d018200041a17c15f2e69d476]))
              (.leaf 7525 0x2001e50796d55d5b26bdc)))
          (.node
            (.node
              (.leaf 7526 (packHex 0 [
                0x100000000000000ff17e1d,
                0x3019736e42b4d67052002668c30100039a46be61b241655e]))
              (.leaf 7527 (packHex 0 [
                0x20,
                0x1d4305c522996c80fc0006882010005b087437fc70d20ce])))
            (.node
              (.leaf 7528 (packHex 0 [
                0x800000000000000026fdcea5c3436cba7e0be041c010d,
                0x586060004f3e5dcc386e8e29c1050004f68310e296f334b8]))
              (.leaf 7529 0x9ca48f33f83df7b1e))))
        (.node
          (.node
            (.node
              (.leaf 7530 (packHex 0 [
                0x200000,
                0xd35340572dfd376d863ba630f411500b7ef07020,
                0xa7217f98de1f5dd6c0001221820002493851edf10e0332]))
              (.leaf 7531 (packHex 0 [
                0x100000000000000025f0bb,
                0x2ef34231397c43301dc0071b22810003431df2f7fa3f17c8])))
            (.node
              (.leaf 7532 (packHex 0 [
                0x8000000000000003bf8c9ec87320ec1e5613e066c0234,
                0x846040001efaee74582a9b1fc105000ac4448035404b3c42]))
              (.leaf 7533 (packHex 0 [
                0x100000000000,
                0x3228a3320c2da3798f85ca3c14a009b428c0c12b694afb,
                0xe73f13664c002b80055c0a08030a90e7aa9150e415900001,
                0x7830400023815dc2fe3c029ec0840003d4304fef7a1ccbac]))))
          (.node
            (.node
              (.leaf 7534 0x267c8ae5a24c9edf6)
              (.leaf 7535 (packHex 0 [
                0x3000000000003912f7cdcd913ca0f5fec,
                0x67a71a2249027f5fc8042b27949dbf6d23275930019c0038,
                0xf0502002b8c05a93105276ab01030002cf8ac07efe98f77c])))
            (.node
              (.leaf 7536 (packHex 0 [
                0x48f23672d901dbc0c6df00268006e,
                0x845020021c0ffef31fa0dfbec10200020491fa1c6c179dc2]))
              (.leaf 7537 0x1000283e825bac147146e)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7538 (packHex 0 [
                0x400000,
                0x1fd6c303ac0a08a4e738c0f0b40b4c05a7a07040,
                0xd70d3c31217d58c2000000cc184001718591c9d20bf2b3e]))
              (.leaf 7539 (packHex 0 [
                0x1000000000000000540925,
                0x22605153d4a303702080083943010002405c715880efbdf6])))
            (.node
              (.leaf 7540 (packHex 0 [
                0xe00000000005d78,
                0x1aaa6a40e8fa6527120a7644c6b6897b8390180000000000,
                0x1de7f12b61ff46640992eb3433035801dee31c28000000,
                0x179f50afe68f4ea5d71a080d5002f3c1420017aa,
                0x23046b3990eee10002540810024c59df33a6f1027c500001,
                0xd43060009f567dc9bd1ec59840870002d27925dad927b082]))
              (.leaf 7541 0x1000368a98aac36d145f6)))
          (.node
            (.node
              (.leaf 7542 (packHex 0 [
                0x20,
                0x7164741e52b3253fc0003dc2010002849169acab059e9a]))
              (.leaf 7543 0x20ad5f16fdb0ee6a92))
            (.node
              (.leaf 7544 (packHex 0 [
                0x80000000000606cccbce8185fa6ac0,
                0x86cfd924386890911a5900c0000000000000020bcafe6a40,
                0x74f604f9f3c0938028c18c0800538868a4eab58f29880005,
                0xb8304000dfa33591c368d5200084006d740f0798493c1cde]))
              (.leaf 7545 (packHex 0 [
                0x15922a,
                0x20f6b905f8608d201300036382810002e70df78152799b92])))))
        (.node
          (.node
            (.node
              (.leaf 7546 0x3ed57c275efac3316)
              (.leaf 7547 0x90a6b9b20a092d936))
            (.node
              (.leaf 7548 (packHex 0 [
                0x800000000000003c5aa55b0fc0159455c5f560818033f,
                0x20604001ac2f14016538ede18105000394f20d78db9c3864]))
              (.leaf 7549 0xa19a4a33497fa9f30)))
          (.node
            (.node
              (.leaf 7550 (packHex 0 [
                0x80000000004952516f7c38ee,
                0x65f01f6b20388f717141d77624010003b440626ef205ebea]))
              (.leaf 7551 (packHex 0 [
                0x60000000000008c929215a1661a70,
                0x824be3b62642f7026e470e08064e3c58ac7e1c6764380023,
                0x38402000b4ba2544e228164cc103000669de3dd33c3e47f6])))
            (.node
              (.leaf 7552 0x10002215e184fbee9248c)
              (.leaf 7553 (packHex 0 [
                0x20,
                0x217e3ea1f849f4917400032c1810003969fd24d92cb021c])))))))

/-- Kernel-checked Algorithm 1 certificate for `7490 ≤ b ≤ 7553`. -/
theorem certChunk_117_ok : ∃ node : CertNode, verifyNode node 7490 7553 = true :=
  ⟨certChunk_117, by decide⟩

private def certChunk_118 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7554 0x35fb0e9553263b4fa)
              (.leaf 7555 0x345ca8cd74aedc7ae))
            (.node
              (.leaf 7556 0x1000423173cfd0146ee28)
              (.leaf 7557 (packHex 0 [
                0x600000,
                0x84cb447836db04252609221b71b2269c2bc8688060,
                0x3f2c8cae5dc8d977c40002381860048c322136003ba79ac]))))
          (.node
            (.node
              (.leaf 7558 0x7e1d4632a87bb48b8)
              (.leaf 7559 (packHex 0 [
                0x80000000000260148c15e065,
                0x8089ec4b34eb8de13e216fd4c40100023a06bd05782a7bf6])))
            (.node
              (.leaf 7560 (packHex 0 [
                0x8000000000027fae45b5e1deb5ecd3,
                0x431b9064586d189bb94900c0000000000000031df4f99ead,
                0x7f796e21114098802af88c08000fbceeb0fd94f6a0100005,
                0xec304000622ceb074048982100840003eab26413612b31c2]))
              (.leaf 7561 0x732fa6d028f891c86))))
        (.node
          (.node
            (.node
              (.leaf 7562 (packHex 0 [
                0x10000000000000005b9e5e,
                0x31770a56063fccb027600b51c30100027c7f045029b9d502]))
              (.leaf 7563 (packHex 0 [
                0xa000000000001e,
                0x16111de4f4bfba6023fee5a1d02040146ff0e12d0c9f0542,
                0x690c62521b805d8013110a0c008f466bbe7dff34faf00008,
                0xe4406002258578e145a9a798810500029011808a41a23de0])))
            (.node
              (.leaf 7564 0x10005ea91c0fe63d058d8)
              (.leaf 7565 (packHex 0 [
                0x240000000000000657d344be768,
                0xad21e8d809c13d0091150c1800acb95a3fb79acf7c58000d,
                0x5440c000bc142cdcfaaa0f99c08b0003d28ce6d3130d8912]))))
          (.node
            (.node
              (.leaf 7566 (packHex 0 [
                0xa00000000000ec263c5a61d19817cb,
                0xb599da62fc408840e6c10100000000000000067daee7b52b,
                0xf491a58415c0a300300e0c0c0052d0d869f9e9e74ce00011,
                0xc8406003175b86cf0e069b64010500028963aae3493b955a]))
              (.leaf 7567 (packHex 0 [
                0x140000,
                0x1affcae7cb17cab9bd2195a82847f8c1a0ff2842020,
                0x1d0e7135a2330a4fe6581181c300a50a181,
                0x80398762a283726b83c2000356080c0188c0fe56d08f1773,
                0x4020400010467139e51b6dd8c0850002bf01e7f72375720e])))
            (.node
              (.leaf 7568 (packHex 0 [
                0x24000000000006c3be201ac3,
                0xd236859cf3d18c6408a00911de20400000000000021995d9,
                0xc9455dc47e3beebc68600624033fce387000000000000000,
                0x9291040fff1bd4bc5bec702300094fe30605901aaf95d03b,
                0xf625aa00c6001ab028500a910eb2f120cc34adc000263102,
                0x8013d1a4ec55e8b6b3f60000368614003b36127ed515deac,
                0xe020a001c8ef23df9b2578b340890006f7e5e6808140b506]))
              (.leaf 7569 0)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7570 (packHex 0 [
                0x100000000000000,
                0x852d4daa9ed9812adaec58618018900cffa8e182f75f080a,
                0xc0bd7aea5780318006ac0a14000cac9ae0ffeaeb03f00001,
                0xb430a0088c5144e5f6d18dab408900039a64511d785ae64a]))
              (.leaf 7571 (packHex 0 [
                0xa000000000026119da3bc79bfa4ed4,
                0xe4e79f23fc60d07f9fa1010000000000000022b99c53a2f2,
                0x3a4d028d37c0e200528a8c0c03650192cf36e8afdfa8001a,
                0xb040400671c48b1153a6090ec10500062bae4940696dc0c0])))
            (.node
              (.leaf 7572 (packHex 0 [
                0xa000000000007a37b8f2c5a6e98f13,
                0xf3187a2fc408840ef89010000000000000000b04b1ec344,
                0x53d77b1a6a40a30030130c0c1069eda11512f19094600011,
                0xc8406001e1b17b045cda07b941050023e33ca1047c0fafc6]))
              (.leaf 7573 (packHex 0 [
                0xc0,
                0xbe9cca9191bab53ad40006ac20b00023ea57b7cf1f3d320]))))
          (.node
            (.node
              (.leaf 7574 (packHex 0 [
                0x10000000000000068fa2f3,
                0xa8e9fb9c9ea4003033e011f12301000278e6502df87385b2]))
              (.leaf 7575 (packHex 0 [
                0xa0000000000002,
                0x3af4ab218fccd9f1ef2340e1d02048147578e122a9a7711c,
                0x94e5596264805d8013150a0c0075c6aa0419b84921280008,
                0xe44060005b40d1d3b80a8d4e4105000cdebc28099bb4dd18])))
            (.node
              (.leaf 7576 0xb159e646ca7dc4da2)
              (.leaf 7577 0x100027c8233f4dd61c49e))))
        (.node
          (.node
            (.node
              (.leaf 7578 (packHex 0 [
                0x300000000001d3951a17942eac0419421,
                0xae3f22c369c4e04308044864f53d4d1c5cead89c021c0058,
                0xec502001182916d9c2e5884781030004dde38372254fa0d6]))
              (.leaf 7579 (packHex 0 [
                0x1000000000000000155774,
                0x959e079390fea1d021a008b42301000473462f938998b248])))
            (.node
              (.leaf 7580 (packHex 0 [
                0x40000000000000013ab047b2bf1cee58a8a6e05400193,
                0xf06020016993edc451f82eb3410201e6e556ae354a9292de]))
              (.leaf 7581 (packHex 0 [
                0x600000,
                0xaf20cd043ccbd96d7f06ec70d1b226ac2be6108060,
                0xa81896ea1a19744140000238186000bf33501989fd9d99e]))))
          (.node
            (.node
              (.leaf 7582 (packHex 0 [
                0x4000000000000005f75c09df1827ab45fc066078402de,
                0x386020011d3a3d7cb3e40975c10200029628e9ae6b20ed44]))
              (.leaf 7583 0x3907cf449f4234cd2))
            (.node
              (.leaf 7584 (packHex 0 [
                0x40,
                0x5a9fafc59d50325bac0004ae2030003aa999cf394642242]))
              (.leaf 7585 (packHex 0 [
                0x2cd02d,
                0x9450ddb5f47b21e014c003e68282001d95a8b47e6b4081de])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7586 (packHex 0 [
                0x103702,
                0xe9a3c08d1c5d7e60106002a1e281000346b68d2e74245e28]))
              (.leaf 7587 (packHex 0 [
                0x200000,
                0x1c544fcd1bb4a7b711959e9713217c81385fc7020,
                0x102fdfaa676f07e21c00017a1820072c9e6d262559a013a])))
            (.node
              (.leaf 7588 (packHex 0 [
                0x8000000000002fa768c1a556422b4d,
                0xf15639a2c039a035bc28e0c00000000000000053d4ef3929,
                0x9fe4c5a750c05e8013578a0800082f4b9018170f60b80003,
                0x783040015c38109aff6be939c08401502468b24a09cc48be]))
              (.leaf 7589 0x100132145d5e336d61ab6)))
          (.node
            (.node
              (.leaf 7590 (packHex 0 [
                0xc0000000000000093a17b72031,
                0xaf49a052efc0c0803f550c08001abcb3598806aef3480007,
                0xac3040035dd66b65c296680340830002671936345397946a]))
              (.leaf 7591 (packHex 0 [
                0x100000000000000019e364,
                0x212c5ad29f38bf701a0005aa228100048c7ddce04687edfa])))
            (.node
              (.leaf 7592 (packHex 0 [
                0x90e53d3728b9ae0c0fc0802b80087,
                0x84506001dd189f4fc95e573bc10500065e4f65915b26062c]))
              (.leaf 7593 0x55b20906a21fbc352))))
        (.node
          (.node
            (.node
              (.leaf 7594 0x439572b45ce763e5c)
              (.leaf 7595 (packHex 0 [
                0x400000000000000370ef19fd69da0f8f001ee058001b5,
                0x6020111d32723c8b4d65e3c1020002260fc740aae4ca92])))
            (.node
              (.leaf 7596 0x10002f3cb10f5f70feac6)
              (.leaf 7597 0x1012ab91c5c20183fed1e)))
          (.node
            (.node
              (.leaf 7598 (packHex 0 [
                0xe000000000034c5,
                0xed72824130d97862df8bea4506be898e3010180000000000,
                0x1f1e16d8022f3aad80bf66c433035b01e1f51c28000000,
                0xb2ca464cdbba2311acc380d6002f7a1420023f2,
                0xc00959f779d46b000256880c001d66942aaac08f5a680001,
                0xd43060004f05d4b22c504143808700032c2d9bf471164c4c]))
              (.leaf 7599 (packHex 0 [
                0x10ac90,
                0xd180badcfd4b99601380038582810029bc9fd021bf86fbac])))
            (.node
              (.leaf 7600 (packHex 0 [
                0x80000000000069334881035bd0df01,
                0x989a4a33847c84d837900c000000000000000aec2089580,
                0x350f119aa9c06f8019758a08001abfb51f5e54544be80004,
                0x2c30400000676b37bf5ac14f008400042aed1713efced946]))
              (.leaf 7601 (packHex 0 [
                0x20,
                0x41e4b203ac7f182a8400070820100023aa6b6ea02a8bace]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7602 (packHex 0 [
                0x40000000000000067388e9a87966ca14e86f2089c0398,
                0x906020001cfa463c563d18f841020011c2b72fb14245bd90]))
              (.leaf 7603 0x2cf19c618d1aadd36))
            (.node
              (.leaf 7604 (packHex 0 [
                0x100000000000676248c71243fbb9817,
                0xbd633224486ae09671c9018000000000000002a4a15204c2,
                0x34cb13ee1840960029dd0c1003d215c0113de64997f00005,
                0xd03080019cc613f99bd4203c40880002dc0981c10c7d7d4e]))
              (.leaf 7605 (packHex 0 [
                0x300000000000001c16420e,
                0x5cdb5255f3032b052e0271fc30300037a4546e85e8b2ace]))))
          (.node
            (.node
              (.leaf 7606 0x11c0fcbc452318ab8e)
              (.leaf 7607 (packHex 0 [
                0x100000000000000124f3cb,
                0xa62464773b0546902e000eab43010002b28384858a6deeb8])))
            (.node
              (.leaf 7608 (packHex 0 [
                0x30000000000087ceedb69f1c1208a6d14,
                0x4c3319e2420272b388041536886812fffa805ec0019c0038,
                0x28502000a6ce7161aa6b5af541030007742b7e9097af2980]))
              (.leaf 7609 0x78c765ce06ffe5c30c))))
        (.node
          (.node
            (.node
              (.leaf 7610 (packHex 0 [
                0x60000000000127534d9f23383943cc517,
                0x9f4f1f22ee83c888c8081426142b9689f8f6213801e8004b,
                0x10506004288bbdcb29cf7f1181060009e3f57acb97b41c96]))
              (.leaf 7611 (packHex 0 [
                0x20,
                0x5b44aaba01f08ac44800092420100025be62527d5704bb2])))
            (.node
              (.leaf 7612 (packHex 0 [
                0x100000000000005da518ef975,
                0xa694e8055b5587307f404ff06382000b1fd5970561697c68]))
              (.leaf 7613 0x200038812dc8c6aa232e6)))
          (.node
            (.node
              (.leaf 7614 (packHex 0 [
                0x80000000000066361c93a9e8,
                0xc5bb28091e438b70f3c0ebf2a3810003a71206d754202bde]))
              (.leaf 7615 0x60b89d16e7110dd6e))
            (.node
              (.leaf 7616 (packHex 0 [
                0x80000000000009,
                0x2c34ef2849488023c3abf9222829181e9ba8e0d0d9e18bbc,
                0x3da512bf0b8049000cae0a08011a738d245e5afe5e180002,
                0xa0304000ca38d81fb9234e3ac084000301e47733d98dcac6]))
              (.leaf 7617 0x21bd6412364ec0192))))))

/-- Kernel-checked Algorithm 1 certificate for `7554 ≤ b ≤ 7617`. -/
theorem certChunk_118_ok : ∃ node : CertNode, verifyNode node 7554 7617 = true :=
  ⟨certChunk_118, by decide⟩

private def certChunk_119 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7618 0x1000676d1f1d1f7bb99ea)
              (.leaf 7619 (packHex 0 [
                0x20,
                0x2857bb424d6bd7b20440014fe2010002d6701781bd422474])))
            (.node
              (.leaf 7620 (packHex 0 [
                0x200000,
                0xb500d24a76d1a15dc322906a71d82b54350f608020,
                0xab6ca8a787ccb138c00027218200030cfbafb1af89f042]))
              (.leaf 7621 0xfd44a17ef72b9f0fe)))
          (.node
            (.node
              (.leaf 7622 (packHex 0 [
                0x20,
                0x855a38c04b99d7b440004bc20100042944deb06a9da7a6]))
              (.leaf 7623 (packHex 0 [
                0x490bd2955f6e18e75927402740071,
                0x9c50200157033c3ecf4fde618102000d0358a2eab74fba5a])))
            (.node
              (.leaf 7624 (packHex 0 [
                0x1000000000003d0268eaa9285,
                0x11846dbf53c08ec15aa1a8524402000238f7ee247ec92a70]))
              (.leaf 7625 (packHex 0 [
                0x183229,
                0xb60fddc4c2a238e01900054d628100041def52c909ba970a])))))
        (.node
          (.node
            (.node
              (.leaf 7626 (packHex 0 [
                0x20,
                0x10e8fa519c4064fd7c4000d7a2010002813c611df9f40ec4]))
              (.leaf 7627 (packHex 0 [
                0x1c000000000001f7d043d3b821c7f33fc69ab44,
                0x5051f03ce7b1c3000000000000000cd3000cc59c823f6586,
                0xbb81760078df18284e4df6d05d2220de992006b000efe142,
                0x31544b2c42945bf4970000ee061000649d4882d293443f,
                0xb82080010286bbcd3e43e1b6c087000a26fce63cffe95fee])))
            (.node
              (.leaf 7628 (packHex 0 [
                0x400000,
                0x42870473bcb914751667e9b0ce0d9407ac307040,
                0x8df76b12ae1e8cc3c0000ee18400edaed292d1fcf43a62]))
              (.leaf 7629 0x10004641ac3c323cbe45a)))
          (.node
            (.node
              (.leaf 7630 (packHex 0 [
                0x1038f3,
                0xde383cbde8b44420112002d28281000940e464ba991ab2da]))
              (.leaf 7631 0x6a3df7ce014716d0c))
            (.node
              (.leaf 7632 (packHex 0 [
                0x200000,
                0x770d733dc96e645074ef73acb1be28042e75208020,
                0x21d7bf8913cd4dedd400024818200379a94d57f272ee9ea]))
              (.leaf 7633 0x1002e2b850df7b084e590)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7634 0x23e436871b8d0354a)
              (.leaf 7635 (packHex 0 [
                0x20,
                0xe83fe7599980d1c440003cc1810003c24d1dd4c36c67d6])))
            (.node
              (.leaf 7636 (packHex 0 [
                0x200000,
                0x87490c28cac70143225522a513217bc1376b07020,
                0x2d64526231414856400017a18200050dc1489a5111cb92]))
              (.leaf 7637 0x2001189e8f05d7e012ae0)))
          (.node
            (.node
              (.leaf 7638 (packHex 0 [
                0x80000000000002,
                0x119f547d957691919204e5e1c01ed012f100e0cf50f94a0e,
                0x6a07ed6af9003b0008d88a080001288aa20cded583d80002,
                0x10304000d1ba0da72f8c8569c0840002caabaef631f5961a]))
              (.leaf 7639 0x5135191cdaef90312))
            (.node
              (.leaf 7640 (packHex 0 [
                0xc000000000000077280d7f0b87,
                0xbb12a7bd43c11e007a8e8c080095fbdacb1a7cc1f6b8000b,
                0xe84040007b41fa70f4f04f784083000851a19ff56c47d71a]))
              (.leaf 7641 (packHex 0 [
                0x100000000000000025633e,
                0x8feb9f02b25b3701fc007efc301000366b68421b408cb94])))))
        (.node
          (.node
            (.node
              (.leaf 7642 0x20343c1e401fc401a)
              (.leaf 7643 (packHex 0 [
                0x4fd69879ad43f2e4cddbc02780072,
                0xc05020016dad86f1955ce45b41020003bf3d94c2a7ca1ab6])))
            (.node
              (.leaf 7644 (packHex 0 [
                0x800000000000fad78afebb99ed857f,
                0xe03ea0635c4c5055cfb100c000000000000000c3c7f5a1dc,
                0x1901ac98d84074801b780a0800846d9633115d1b03880004,
                0x643040002b9a2b5a16b296294084000287a4eeb71305f2ee]))
              (.leaf 7645 (packHex 0 [
                0x6000000000000093a8afe43fffab0,
                0xa4d6b64616c17000ba118e08007cc96681dcb9449cd8000f,
                0xbc40400204b235798809591440830002b1b1c72cdfcafade]))))
          (.node
            (.node
              (.leaf 7646 0x37453020a6455364e)
              (.leaf 7647 (packHex 0 [
                0x1a81be,
                0xe8674018d19329a018e00544c2810002113bbaa195b121b6])))
            (.node
              (.leaf 7648 (packHex 0 [
                0x100000000000000061559f,
                0xa3e1945176ddf1f0204008226301000bbee9e8a930c1b19c]))
              (.leaf 7649 0x278a3a1bba9e5d06e))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7650 (packHex 0 [
                0xa0000000000001,
                0x62f59119fa64d421a206abe1c81f48136c78e1247d84772a,
                0x210b6e8418805b80124c8a0c004a0b30cf4bdcedda480008,
                0x9c4060033ebf200328b6c51fc1050004564c75405fc07ca8]))
              (.leaf 7651 0x9fed128697389671a))
            (.node
              (.leaf 7652 0x10003d34da9d53df996ee)
              (.leaf 7653 0x200024d81f86f2b32b4bc)))
          (.node
            (.node
              (.leaf 7654 0x2c97de0321af89166)
              (.leaf 7655 (packHex 0 [
                0x20000000,
                0x36c9678514749929d043853829701390618182b8d2,
                0x420ebc9badee220005638808008308b59a814e3f2d880001,
                0x7c30400108c755b65d93c0b7c0840005df7efacdb6a24cb0])))
            (.node
              (.leaf 7656 (packHex 0 [
                0x20000000000023460d89f6d80f035786d1b43c6,
                0xa89640a7481203800000000000010f4ef8cef78093cc8047,
                0x485c05d202f79438600000000000000048646f3afa9aaf2,
                0x9c734f01cc006bc828501655941e05415c1c0860007a5102,
                0xa226f8c5c9b089dd500008a86100081c141e8aab910f2,
                0x18208001718503679cdbfc0f40880007a250bc67c30c7a70]))
              (.leaf 7657 0x31652c60c29d6076a))))
        (.node
          (.node
            (.node
              (.leaf 7658 (packHex 0 [
                0x140000,
                0xbc333d08f7f6fb5384523103d48d8dfa1446462020,
                0x4bb9583b3bddb533bd540e81fb00c7e8181,
                0x8066fc6ac3c12076d2ef0003d9880800779b03f8fef42fb0,
                0xd8204000c66919f532b1c7ff80850004c878434660b6bca2]))
              (.leaf 7659 (packHex 0 [
                0x45d33a17e05a0dc2d187c02780073,
                0x985020001f676df147213036c1020003b6b807cd4189080c])))
            (.node
              (.leaf 7660 0x1014188b4ed0e8e76f0ca)
              (.leaf 7661 0x100029b64a6f74d8dd9d2)))
          (.node
            (.node
              (.leaf 7662 (packHex 0 [
                0x80000000000007473c51b88a,
                0x3542ec1df15b879088c05a1f638100036feb15e46ac11792]))
              (.leaf 7663 (packHex 0 [
                0x20,
                0x2223e4add10a49607c0004b42010009dda3917fd152a07c])))
            (.node
              (.leaf 7664 (packHex 0 [
                0x1096f9,
                0xd4eb14279dd6f2800d0001cfa28100027e864b4bc381c112]))
              (.leaf 7665 (packHex 0 [
                0x6000000000029f7e45,
                0x89b9f34b1a8ac88e87b240393454499c80a0000000000000,
                0x28c5caa63a26293d1cb049a16416580b19c8e106aa352a70,
                0xb6722d31fd0045800bb20a0c00c5efcb069ca161e8b80006,
                0x2830600147fe46908cf4252dc106000a5cf146ebacd2cb44]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7666 (packHex 0 [
                0x60000000000000e162de95c932b3e,
                0x52a82be1ac1cf01111e8e0802953797c510f9e64b380014,
                0x50402000e211b7032a724764808300057ebb2ee76c77bed6]))
              (.leaf 7667 (packHex 0 [
                0x54c0b20e00f222b42c59803d400ee,
                0x3450200043832662a83d367501020065da439658cc796554])))
            (.node
              (.leaf 7668 (packHex 0 [
                0xc000000000000009a6b29670e9,
                0xadbfd3348240e68055808c080029371295cc4b3761080009,
                0x5c40400093b97625b5bc49dc808300049026eb18ae899b56]))
              (.leaf 7669 0x76cd5d4fce6ec107e)))
          (.node
            (.node
              (.leaf 7670 (packHex 0 [
                0xc0000000000000616ed5965547,
                0xc78828917bc0f3805dac8c080014bf67865c6fab2b000009,
                0xf44040019f1fe43ac8c40e1300830002dded87bc5f623d4e]))
              (.leaf 7671 (packHex 0 [
                0x200000,
                0xdea907ad1452f9510725d090f411380b65d87020,
                0x1dcde0ae475e76f34c00012218200069f316fe95689e108])))
            (.node
              (.leaf 7672 (packHex 0 [
                0x600000000000004b1bd33309918d6,
                0x866c4a9e16816c80b7488e0800c3ad3e7f28e04d7c90000f,
                0x94404003cd7cb1deba7271538083000203cec5519d3622fc]))
              (.leaf 7673 (packHex 0 [
                0x100000000000001dc6e858c66,
                0x8d31d956452385e05fa031a663820003a57b1d36417a1762])))))
        (.node
          (.node
            (.node
              (.leaf 7674 (packHex 0 [
                0x800000000000d8802a4e8f70c1017a,
                0xf3439c63684dc0588ed900c000000000000000fa9894fa19,
                0xb241541b72c076001c1f0a08005a4b1f6c1540d034280004,
                0x743040002932fd182ebe884140840023e8d300d1b3d0ff7e]))
              (.leaf 7675 0x39e0e5f7a7dcd3ede))
            (.node
              (.leaf 7676 (packHex 0 [
                0x20,
                0x810523e479d6e58380004b82010003c18cb0f922e178ca]))
              (.leaf 7677 0x20005e952928bc0068b70)))
          (.node
            (.node
              (.leaf 7678 (packHex 0 [
                0x10000000000000001bb4ce,
                0x3ee6fdeb18c0aaf01f8007cdc30100084d3f4da733990ab0]))
              (.leaf 7679 (packHex 0 [
                0x80000000000002e8082f1674,
                0xb3c2d704e4628780868057a76381000c3b16e27c1a23178a])))
            (.node
              (.leaf 7680 (packHex 0 [
                0x400000,
                0x6752440e6f7ac5f531a71a93fb2663eac621fd88040,
                0x231bc4a970357772c8000352184000d7dccb97b394241ea]))
              (.leaf 7681 0x500c2ec11a8bb3290))))))

/-- Kernel-checked Algorithm 1 certificate for `7618 ≤ b ≤ 7681`. -/
theorem certChunk_119_ok : ∃ node : CertNode, verifyNode node 7618 7681 = true :=
  ⟨certChunk_119, by decide⟩

private def certChunk_120 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7682 (packHex 0 [
                0x3000000000001955416032696b210bb79,
                0x58471741f181e815080408d247ea11d6618c23a40174002f,
                0x80502000abf523caff48e8df81030002258ba20054e09b62]))
              (.leaf 7683 (packHex 0 [
                0x20,
                0x3395f87b376f5d77380003b618100024628ca97e3134e4e])))
            (.node
              (.leaf 7684 0x10002602829f503b2eb56)
              (.leaf 7685 (packHex 0 [
                0xd0e77233bc07893ec952c028c0079,
                0xa450a001083e2dc138f8d999c1080004cdd66e5fe1d3eff6]))))
          (.node
            (.node
              (.leaf 7686 (packHex 0 [
                0x20,
                0x231e9e96a584f9c70d400109220100284254740f7d2aafd0]))
              (.leaf 7687 0x41871dcbe3a81e1cf8))
            (.node
              (.leaf 7688 (packHex 0 [
                0x20,
                0x19b4cd68a5379d40640005e82010003fdcdd2238a9837b4]))
              (.leaf 7689 (packHex 0 [
                0x8000000000004968c81d38fd,
                0x2112cad6625489b0c1c0a0f983810003c9c282a65b3df8ce])))))
        (.node
          (.node
            (.node
              (.leaf 7690 (packHex 0 [
                0xc0000000000000738059f1d1b3,
                0x592654597dc1128072440c080015ef336e9ce669c938000b,
                0x5c404001187fa679193dbe12c08300434fd29390629c53b8]))
              (.leaf 7691 (packHex 0 [
                0x8000000000025201dd16c4c1,
                0x13f746e57dc58fb17ae1ec39e4010003062055ed4f0df896])))
            (.node
              (.leaf 7692 (packHex 0 [
                0x10000000000019fb0b4af810d,
                0xd6f1bd1633948b60f1e0e90de3820007cc952fcb7a3b9242]))
              (.leaf 7693 0x10002afbff865bf154e3e)))
          (.node
            (.node
              (.leaf 7694 (packHex 0 [
                0x20,
                0x1bd30f687a29f9068c40015342010053a65845e8805a60a6]))
              (.leaf 7695 (packHex 0 [
                0x20,
                0x324dec77ec7631a8f800055820100095ab465d97ec6a8c8])))
            (.node
              (.leaf 7696 (packHex 0 [
                0x20,
                0x113effecb424aa85080000d9e2010009236e937bb4a7924a]))
              (.leaf 7697 0x3d285d7c3e8d8d4b6)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7698 (packHex 0 [
                0x100000000000000041b96e,
                0xa39b31e965a2847025600a66830100071fa23ad315d9b0b8]))
              (.leaf 7699 0x4cd75a92562af2586))
            (.node
              (.leaf 7700 (packHex 0 [
                0x1c00000000000dc81c19d38b0a93e6ff5d2dac5,
                0xc87b5078502203000000000000004a0a160832f408edb9ee,
                0xc9821400d8991829e10b9c63c3578083365008f00185f142,
                0xd208080b6498e83d900015e881000907110ee3e66a94e,
                0x20208001b48e9f513b82e96040870003780904a981da3156]))
              (.leaf 7701 0x20003599c808f82d1e756)))
          (.node
            (.node
              (.leaf 7702 0x6c796de13b1f63e00)
              (.leaf 7703 (packHex 0 [
                0x80000000000179db05d215fd,
                0xbe76b15befad8c91158125004401001a1fb623d56932dd5e])))
            (.node
              (.leaf 7704 (packHex 0 [
                0x20,
                0x47961e62bd416bf59c0009ce2010009a5d64e796cc4cea6]))
              (.leaf 7705 (packHex 0 [
                0xc000000000000017aec99d3f30,
                0xe7f88c459a410c006db60c08009479c9c34257252320000b,
                0x10404000c87f9cc344e9082cc083000328604c1a96cbe44e])))))
        (.node
          (.node
            (.node
              (.leaf 7706 0x10007e6b3385fbb41e62e)
              (.leaf 7707 (packHex 0 [
                0x60000000000019f5fa8b851708333,
                0x9dca69e62b037c832f1c0e080c0344d2c55f6cf5efb8002a,
                0x1c402000139a6b81d6d36eecc103000cdb03b8738c3882a6])))
            (.node
              (.leaf 7708 0x100032204f3b0e5be835e)
              (.leaf 7709 (packHex 0 [
                0x60000000000000010e5daa,
                0x1c967ec93ba03025c00a9603080003fff6fff4f2214140]))))
          (.node
            (.node
              (.leaf 7710 (packHex 0 [
                0x40000000000000002c15e1057e91dc17b288604e40167,
                0x40602001ddf28cb0857cb80201020004d804de2846a0401a]))
              (.leaf 7711 (packHex 0 [
                0x20,
                0x315b2812363621448940013f82010005d299012a2cc36d92])))
            (.node
              (.leaf 7712 (packHex 0 [
                0xc00000000000007c7de1f276df3a1,
                0x7893e5c217c18600cd048e100072078a275cac3305580010,
                0xc84080018b200055eb1e106cc087000360f1555abf03e86e]))
              (.leaf 7713 0x20d3c2f659c478f74))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7714 (packHex 0 [
                0x80000000000044fb1d348390,
                0xf0b6044c0ab48a60d400bb0583810002298579c890775d88]))
              (.leaf 7715 (packHex 0 [
                0x10000000000000001d4fa0,
                0xf0ee25629442e0d0220008dba3010004ddcc35a28e725af6])))
            (.node
              (.leaf 7716 (packHex 0 [
                0x400000000000000487cc62d0eadb49c7b9706075402c0,
                0x1c6020015d8a8aa46cc41c0941020006b6a02df013551d44]))
              (.leaf 7717 0x10003e2fb98aa93b0d34e)))
          (.node
            (.node
              (.leaf 7718 (packHex 0 [
                0x100000000000000015470e,
                0x87140856daee58b01cc006b2a281000438766d1cccf32ce4]))
              (.leaf 7719 (packHex 0 [
                0xc00000000000000482512f7aa2,
                0xd7ea8087b5c0b18037638c08004c5b535234bdef60980007,
                0x304000c47bb9bd0ee9f2428083000353315775a4af626c])))
            (.node
              (.leaf 7720 (packHex 0 [
                0x23ced5,
                0xb24ce3d76c706201360037e22820007f09699f5f13f57a0]))
              (.leaf 7721 (packHex 0 [
                0x20,
                0x399a3c6f12b9c8a500000de4201000340a7b2398f45c10a])))))
        (.node
          (.node
            (.node
              (.leaf 7722 (packHex 0 [
                0x180000000000,
                0xa4c516a66909145db57a193c4184c70364731c28000000,
                0x84f9b4ad9ca15af8b8022811f004d851820366d5,
                0x6fc5e456c73705000375880c0092c088bac94fb371f80002,
                0x78306002d2d47bfded3c2a164086000227a4ad65afe1d608]))
              (.leaf 7723 0x220f373b735e60634))
            (.node
              (.leaf 7724 0x10006e2e67749b1c7f134)
              (.leaf 7725 0x2000aaece9dc664db9ab4)))
          (.node
            (.node
              (.leaf 7726 0x335c11192c92bb79c)
              (.leaf 7727 (packHex 0 [
                0x8000000000093717b1a0cc0c,
                0xdef9ec6e41169151b24269b6840100158af4298651212d32])))
            (.node
              (.leaf 7728 (packHex 0 [
                0x180000000000,
                0x3309de611161ad5fa1914f1fc568702066afa1c28000000,
                0x4d4b51ef86b1855628158818b0083de182011cd4,
                0x1a33925ed97d7900054a880c0038612fe115b6acbaf00003,
                0x64306002219b3568daf2ea3bc10600088ee678306cd41170]))
              (.leaf 7729 0x4bdabe79c1ae3bfaa)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7730 (packHex 0 [
                0x256c3e,
                0x58745c89228b5d201360037e42820002c54f59c8eb74e6da]))
              (.leaf 7731 0x36caa93a185193740))
            (.node
              (.leaf 7732 0xde2917ccb22f6738e)
              (.leaf 7733 (packHex 0 [
                0xc000000000018da,
                0x6e79140cf27f906e4fb8263b857e86caf610140000000000,
                0x4513db1ccedfa6e9b1204dc11f007b2c0c104a458f114,
                0x395d44ff4b803a8008b90a0c004905738e5a8d8ad9500004,
                0xf03060002b558f7765ece8ec41060005c2671770701ae366]))))
          (.node
            (.node
              (.leaf 7734 0x31f2b5315d65dd746)
              (.leaf 7735 (packHex 0 [
                0x60000000000000bf878b82447ddfe,
                0x256558b61bc1e58127420e08011f29fe8f2588fbbca80015,
                0x64402000b2c10073b2832417008300028564262366e243e2])))
            (.node
              (.leaf 7736 (packHex 0 [
                0xa0000000000000,
                0xc7bc1ec8e87f02ce502781618018b00d1798e10b94222585,
                0x14c68779d8804b800d578a0c00fc745d75301a68b3780006,
                0xcc3060011379a2398d6b6c0181050002358639bc942209be]))
              (.leaf 7737 0x20a06b07c585eaf46))))
        (.node
          (.node
            (.node
              (.leaf 7738 0x10003a03bb0c1f13b2114)
              (.leaf 7739 0xab5bd4f02bc54974e))
            (.node
              (.leaf 7740 (packHex 0 [
                0x14000000000002ed93043df310f6614,
                0x42da5ce2783168299450e2000000000000000301247b5a6f,
                0xaa7faf3a5fc0838021a10c1800bbff8d99048e3af418000d,
                0x9840c000de4c26139a3f8fe9c10b00033e1c0308fcc3721e]))
              (.leaf 7741 0x1000360c032bbdc15475c)))
          (.node
            (.node
              (.leaf 7742 (packHex 0 [
                0x140000,
                0x517b13b30f6017838ca78b4ce4818c5a1080ef2020,
                0x194673b9b7b88dc5b2188581cb00a980181,
                0x80134bd32f435d859e1a000366080c018f39d68ad92a2d67,
                0xe0204000537f9e751270c71d80850002206c1a66b8a6e586]))
              (.leaf 7743 (packHex 0 [
                0x2400000000002516d37b153c,
                0x77af599af917646588c80959b92040000000000000380147,
                0x19715abdbd97c2ccc861063e03564a387000000000000000,
                0xc07e62101696287ec5bdb02380098703060518f394f4182a,
                0xfee79a00ca001b322850096055c1d09216dd61a00026d102,
                0x8029206f6a76abae8d0e0000370614005a17e515492e6a95,
                0x7820a005783faa310d20db7f808900044476e948a06d7ff2])))
            (.node
              (.leaf 7744 0)
              (.leaf 7745 (packHex 0 [
                0x100000000000001,
                0xb85069cbc73e840c6ce006e18418f80d5998e18253c555d6,
                0xf7afed795780328006cd0a1400c8d9768221a7625d200001,
                0xb830a001473115174cc1cc85408900040dcac168995d855a])))))))

/-- Kernel-checked Algorithm 1 certificate for `7682 ≤ b ≤ 7745`. -/
theorem certChunk_120_ok : ∃ node : CertNode, verifyNode node 7682 7745 = true :=
  ⟨certChunk_120, by decide⟩

private def certChunk_121 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7746 (packHex 0 [
                0xa000000000017378cb7dbed21ef1e8,
                0xc05cd6640c62d884131901000000000000001ece9fa2aa02,
                0x36fd97076f40e58054c58c0c01e6b3eed89124ae9058001b,
                0x344040009ca6550eb5a87d994105000366362d0215bd2d26]))
              (.leaf 7747 0x36f696b83308ac81c))
            (.node
              (.leaf 7748 (packHex 0 [
                0x1400000000000195d0bdea832ff8d37,
                0x70b56062783168299ba8e20000000000000000bff79e26e2,
                0x5deffa0883c0838021a50c18008979cd441fb3b4d378000d,
                0x9840c00058264311aaacbbd2010b0004ae86cadb99b0746c]))
              (.leaf 7749 (packHex 0 [
                0x200000,
                0x6e524d5e99e818b725d382b0c80d1c073c587020,
                0x128e1bd7827cca8b640000e618200027df90e889399ea06]))))
          (.node
            (.node
              (.leaf 7750 0x259b0d446c100bc4c)
              (.leaf 7751 0x55b2a6b237578e63c))
            (.node
              (.leaf 7752 (packHex 0 [
                0x6000000000035afece,
                0x85fdb04a69bed176385272408066f3a480a0000000000001,
                0x624db6e94bf626d3744794618018b80d1c38e10787de1e30,
                0x604bc18894804b800d5b0a0c006456bac74da8a706900006,
                0xcc3060010a277c1a0122c9e941060018a5463c7a73174c06]))
              (.leaf 7753 0x10006466f6a1fd5c97ad0))))
        (.node
          (.node
            (.node
              (.leaf 7754 0x100032132abce9df118ec)
              (.leaf 7755 (packHex 0 [
                0xc00000000000420,
                0xb50998b1d4fd344e9a21fe3b858086cf1510140000000000,
                0x66a2ec1a4e8a4531899f36411f807b680c1078b67ac9d,
                0xaae637b8c0003a8008bc8a0c00bb112a00854c65c0c00004,
                0xf0306003f1aca25d52d6045881060003bd865e596baf4270])))
            (.node
              (.leaf 7756 (packHex 0 [
                0x80000000000017c435df8b08,
                0xda839e2a0f4d88e0aa808228038100020f4e758b4e58266a]))
              (.leaf 7757 (packHex 0 [
                0x1000000000000fb5b85a9f22e,
                0x8e3ab68382f98cb118a12a8e04020009afb5f459127614de]))))
          (.node
            (.node
              (.leaf 7758 (packHex 0 [
                0x8000000000050377d98b18bd,
                0x29b337a3c4758fb17a41eae7040100057b102937f62a60b2]))
              (.leaf 7759 0x45a1fb098bb66a8a6))
            (.node
              (.leaf 7760 (packHex 0 [
                0x180000000000,
                0x2db34e300c5ae4862a89b45b145687060670a51c28000000,
                0xdd841fc4fce5d3051811f818b00843b1820b3363,
                0x28f7b58239ea7200054d880c00d1d2b0efebf89143200003,
                0x64306000fa11416332d8dfd2410600417973fa96fbe0f5a2]))
              (.leaf 7761 (packHex 0 [
                0x200000,
                0x426328d21a6ab7c4b5a3bf89eb1e22cc43805b88020,
                0x22f64534c6efd48a040002821820007697526bc2f094a20]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7762 (packHex 0 [
                0x2764bd,
                0xe96af6c967e338019a0058802820004d6a9783437550afa]))
              (.leaf 7763 (packHex 0 [
                0x20,
                0x9352135a1dba2347d4000a1820100076e7e5f7e53f46a52])))
            (.node
              (.leaf 7764 0x7fff9835207ab4d4c)
              (.leaf 7765 0x10006bc378c81ddf2deba)))
          (.node
            (.node
              (.leaf 7766 (packHex 0 [
                0x180000000000,
                0x706c5282912fe7a024683a6c4184cb0368921c28000000,
                0xf4bcefb873bda9748b9c5811f004dd0182003646,
                0x2a2c991dc92b5000378080c000306e12166b472f2180002,
                0x78306004979e3ab23c1ebcf6008600034831fcfaed49e092]))
              (.leaf 7767 (packHex 0 [
                0x80000000000ea0e5eedebd1e,
                0xf971cbcccb919131aee261b0440100869f394b743427ba58])))
            (.node
              (.leaf 7768 (packHex 0 [
                0x80000000000030f8745c7f6d,
                0xee7d8c448fe388f0ac20841ec381000853b792b5758b7f14]))
              (.leaf 7769 (packHex 0 [
                0x100000000000000c76fec6,
                0x5f49816cedf0497053a027bc63010020412d9481e6538996])))))
        (.node
          (.node
            (.node
              (.leaf 7770 (packHex 0 [
                0xc00000000000000f35bbd98602,
                0x63576bcea7c0ce8047060c08013f5f525700859703f80008,
                0x444040017fb3efc01138a4b380830002f31c4a0f700163ba]))
              (.leaf 7771 0xa40d6b07bf1b30be4))
            (.node
              (.leaf 7772 (packHex 0 [
                0x8000000000016d5db5827a5f4e8be6,
                0x9de49223f860607e9fe100c000000000000001085584cf01,
                0xf111d5e9a7c08b0024c08c08006a603d68e25acb8bd80005,
                0x54304000b8e376903a8927e44084001272f03d20598aaf8e]))
              (.leaf 7773 0x20002c88b004fe3a5d978)))
          (.node
            (.node
              (.leaf 7774 (packHex 0 [
                0x80000000000004,
                0x8b7aa99bf921b101e1c5fee1f423d8185e38e0c18a9c36bc,
                0x3d17503ceb8042000aad8a080047be9c8281e734d5480002,
                0x5430400315dc524aaeac91f640840005c18fb31b0188094a]))
              (.leaf 7775 (packHex 0 [
                0x10000000000000001b6ed7,
                0xe28912c1eb2c2f701a2005bb02810013a1dd196c966bb2be])))
            (.node
              (.leaf 7776 (packHex 0 [
                0xc000000000000201d74d51b9b2d06,
                0x9bd6a24617c18780ce6f0e10011ed27ee535de30ad580010,
                0xd8408001c1398c5906cfb7a9c08700024bcedaf4f49c9dc4]))
              (.leaf 7777 0x22dc8788f8e7b445e))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7778 (packHex 0 [
                0x8000000000001ef2ba77c892,
                0x79ea12359b8b10e900daf4c38100029a28dc71ebd1c752]))
              (.leaf 7779 (packHex 0 [
                0x8000000000016643d3486bc048b015,
                0xf63fd9e3704e8059fa1900c000000000000000b892e73bcf,
                0x215cc9a5fbc077001c718a08009d45511daf7986d1880004,
                0x7c3040004348dc167fe74fb540840018a111132a7049d17e])))
            (.node
              (.leaf 7780 (packHex 0 [
                0x20,
                0x1cb939bc3faeda4bcc4000f44201000c0532cd40a49be372]))
              (.leaf 7781 0x10004f82e9b5de82cb402)))
          (.node
            (.node
              (.leaf 7782 (packHex 0 [
                0x200000,
                0x681a4107732afbbb14851bd311814e80fbfd87020,
                0x2aa5dfc6b999b998e00001541820047ce4a331a01d1c4f8]))
              (.leaf 7783 (packHex 0 [
                0x8000000000000130afac66e1,
                0xc0423790474e86b0732043946381000388a44c2d07fa9260])))
            (.node
              (.leaf 7784 (packHex 0 [
                0x4000000000000004cc96f92a7d9c9a5456c22073402aa,
                0x746020007c2ff79447367b16c10200c235f322a3666067ee]))
              (.leaf 7785 (packHex 0 [
                0x100000000000001c3803ef,
                0x1bce48ef8f73a3d057e02b190301000d60350bffcf258266])))))
        (.node
          (.node
            (.node
              (.leaf 7786 (packHex 0 [
                0x6000000000000178f62604cdac35b,
                0xafe766ba16416500b1380e08005312bdbe786195d220000f,
                0x384040004fd73974f1e0793dc083000848cb7da05660f0ac]))
              (.leaf 7787 (packHex 0 [
                0x20,
                0x1057c664aa62f97b90000596201000266243dc2a45cb500])))
            (.node
              (.leaf 7788 (packHex 0 [
                0x1c00000000000ab2b986760cef0bf557f6c4dc5,
                0xd07c2079b021c3000000000000007d7c48eda91e9b2103ca,
                0xf9821700daa8182eeea8229a2ebc33cc560009000188e142,
                0xe9bb63406a7368cdd00016088100040f2687cb535fc6a,
                0x482080059a618b6e8365d2b1c08700075b9ce522ed284b1e]))
              (.leaf 7789 0x10005f3ba365bf70edbec)))
          (.node
            (.node
              (.leaf 7790 (packHex 0 [
                0x60000000000003ff5ec4761b62b86,
                0xb465e5de1e422401698b8e08021b350f19707823f2f00018,
                0x7c402000f18b2fd8bfb77f92408300225559d6349e9fc2ba]))
              (.leaf 7791 (packHex 0 [
                0xc00000000001939,
                0x5e5a92f31d9f016d7c5af638851b0601ee10140000000000,
                0x258dba1943e226194ad45ac10e006f298c1010dc57512,
                0x15e8c4999880378008088a0c0023c71fbef110419ff80004,
                0xa43060009c113a906c849cbf41060003d627aa6a3686a6be])))
            (.node
              (.leaf 7792 0x3da4550bfbc15f2f0)
              (.leaf 7793 0x2a89a8ee779626162)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7794 (packHex 0 [
                0x200000,
                0xda617a8a529c9983e90a8d291581bf4198fe07020,
                0x10a053b3b2721c4f800001b018200090aeeb4c080e2cde8]))
              (.leaf 7795 0x671a88440a9ee6726))
            (.node
              (.leaf 7796 (packHex 0 [
                0x400000,
                0xf2d395dacc03e9987a91317e71fa2fec3ebe4c8040,
                0x233d2047e3bfcaa9900002a61840005277b1f11dd70235e]))
              (.leaf 7797 (packHex 0 [
                0x1800000000000197becb4efd2,
                0xb9d7cfc62e2c88c0a7c07eb0238300032dd9166cbe89d0d0]))))
          (.node
            (.node
              (.leaf 7798 (packHex 0 [
                0x80000000000003779965506f,
                0x56c4ae45a0be86406820393dc38100099055c47f7ac7a0ae]))
              (.leaf 7799 0x2309bfaa31eb1bac2))
            (.node
              (.leaf 7800 (packHex 0 [
                0x600000000000015315a47bc442faf,
                0x83b9c0fa1a41c301051b8e08013b8490a9de4a4978980013,
                0xb44040015a1a518c61c98d5180830002c564ab63e93dfa6a]))
              (.leaf 7801 0x5bbe217484a6687572))))
        (.node
          (.node
            (.node
              (.leaf 7802 (packHex 0 [
                0x20,
                0x7f4c0ef56b3405b2600009ca2010005786b6f4a95a72ca0]))
              (.leaf 7803 (packHex 0 [
                0x8000000000012d879bd00b6deadb7e,
                0x126859639853a8640e2900c0000000000000008975494ce7,
                0x736dac2db5407d001ecc0a080078b407f7f961de05f80004,
                0xbc3040008f24a0e9a53d3aa9408400063a5b4b4d2edf73d6])))
            (.node
              (.leaf 7804 0x37e6863adc2dd104a)
              (.leaf 7805 (packHex 0 [
                0x60,
                0xd8a74c81ab726bb97c000c50205004e9a7d0338d1cd8b32]))))
          (.node
            (.node
              (.leaf 7806 0x8ec122f0ed40b26b8)
              (.leaf 7807 0x33de76aa2db7f7de6))
            (.node
              (.leaf 7808 (packHex 0 [
                0x40,
                0x66c9370ae493bbb10800035818300039a923ccb11d4d48e]))
              (.leaf 7809 0x3cb635a7f208df864))))))

/-- Kernel-checked Algorithm 1 certificate for `7746 ≤ b ≤ 7809`. -/
theorem certChunk_121_ok : ∃ node : CertNode, verifyNode node 7746 7809 = true :=
  ⟨certChunk_121, by decide⟩

end Papers.arxiv_2406_06191

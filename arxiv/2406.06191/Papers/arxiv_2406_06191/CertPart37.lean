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
# Algorithm 1 Kernel-Checked Certificate Part 37 (`9410 ≤ b ≤ 9729`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`9410 ≤ b ≤ 9729`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_147 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9410 (packHex 0 [
                0x100000000000000,
                0xbf57cd9ae89957bbce7039e1ac1ca010c150e188416d566c,
                0xa7ca492c1600378007ff8a1401c29052651f9214cd100001,
                0xe830a0068a5494a7945f828a40890008cf9432fe5232f368]))
              (.leaf 9411 (packHex 0 [
                0xa000000000066cdb6b7a3f660b9f7a,
                0xbf22f9249875c0b0e0b90100000000000000616ff58e4a11,
                0x5f8fdd36bdc107006a650c0c0476280944f468b726d0001f,
                0xfc4040003087824a339c2efe4105000db8d6bb7f0b55808a])))
            (.node
              (.leaf 9412 (packHex 0 [
                0x10a681,
                0x29306cae4d949c800e00020b0281000704e365c365ca6fd2]))
              (.leaf 9413 (packHex 0 [
                0xc0,
                0xa301608cf7138dba6400080020a00034936ecc32c93c256]))))
          (.node
            (.node
              (.leaf 9414 (packHex 0 [
                0x20,
                0x2269cb75ef652eea8cc0010fa2010002596e48b88551c324]))
              (.leaf 9415 (packHex 0 [
                0x10207a,
                0x310d257126d2c4200da001f4228100024f7e0b88d3cc315a])))
            (.node
              (.leaf 9416 (packHex 0 [
                0x10d3ee,
                0xdc01f8a936ccbfa00de002012281000378846bfae657ff26]))
              (.leaf 9417 (packHex 0 [
                0x8000000000017fd70d992749,
                0x6ae50bc40e248d2127e1460a84010003ffdd3382d3340ec0])))))
        (.node
          (.node
            (.node
              (.leaf 9418 (packHex 0 [
                0x200000000000000bf1ab91,
                0x33bc4c36bf847cf04e20236f0302000487ef831de43aab02]))
              (.leaf 9419 (packHex 0 [
                0x1000000000000001a42d99,
                0x53416cd7b3450eb037801418e3010002038e6fb5413b3b0a])))
            (.node
              (.leaf 9420 (packHex 0 [
                0x400000,
                0xec7ad1581ac32b7c18ac01651621cf01b149c7040,
                0x8acef1d36bc447d600001b6184000d0871727cc9708d38]))
              (.leaf 9421 0x2eed780e0752874a6a)))
          (.node
            (.node
              (.leaf 9422 (packHex 0 [
                0xc00000000000003690e5b416db,
                0x158aa7f3f2c1270080b48c08001e98470c7af80f54f0000c,
                0x28404000b15d05f85b70a881808300036903506f69407ab6]))
              (.leaf 9423 (packHex 0 [
                0x10000000000000007beeb8,
                0x63214d252a2755502dc00e88e30100026da3b5fea51bb39a])))
            (.node
              (.leaf 9424 (packHex 0 [
                0x8000000000007f9852fe11e6,
                0x9d4efa62283b8b60f100e7932381000472d331a04e455cb8]))
              (.leaf 9425 (packHex 0 [
                0x4000000000000000a7e972d7cafe5ac191ace04f80171,
                0x206020004108e35a4ffdadfc81020002133d7e17db5ae556]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9426 0x25e9bc4470da8f00c)
              (.leaf 9427 (packHex 0 [
                0x8000000000000d2ff16ab2f7,
                0x9064b780d01d88709ee073b603810002e148a95f9c1652ee])))
            (.node
              (.leaf 9428 (packHex 0 [
                0x400000,
                0x20acbd72eccc022bf6fa17cf0fc12200c6c287040,
                0x4682994d6154a80f5c00012818400027231cfafb1fe9448]))
              (.leaf 9429 0x200048b6cc635ff57a88e)))
          (.node
            (.node
              (.leaf 9430 (packHex 0 [
                0x80000000000003,
                0x52e8bf373ab2fbb04d6605e2502d1823b848e0d4d0cd7837,
                0xadad7ced15004e000e1c8a080061e95e0ba5bc856b000002,
                0xc830400086fdaa2fe2bed4c44084001c7e0ae3a36e691edc]))
              (.leaf 9431 (packHex 0 [
                0x20,
                0x16403fc50ec5c56e68000454181001310e07dddf29b3554])))
            (.node
              (.leaf 9432 (packHex 0 [
                0x4000000000000009d38a23b17a664875c76c606a80258,
                0x6860200160d79edeb22acbfcc10200032fa13057c7be2e56]))
              (.leaf 9433 0x256cf708ecaa68daa))))
        (.node
          (.node
            (.node
              (.leaf 9434 (packHex 0 [
                0x400000,
                0xd2a7f5e1d5924712fc1e10e4df22a36444d31088040,
                0x3ed442a1445ef5080002e418400424eab90ccb4d3fc9a]))
              (.leaf 9435 (packHex 0 [
                0x20,
                0x7e7358d5e32d78f052317a824f010216181,
                0x80d4e4fe68f556c422c800049f0808004b080ba81d2398e7,
                0xe82040008aa6bcf08160b3fe4084000421c1d0837fb89ada])))
            (.node
              (.leaf 9436 (packHex 0 [
                0x1000000000002110ce15c1011,
                0x10ab61589c108d712fe154ce8402000332ab1ce07ffac6ca]))
              (.leaf 9437 0x20002c3d2a399fdf17cfa)))
          (.node
            (.node
              (.leaf 9438 (packHex 0 [
                0x200000,
                0x5db8e838d39b2c020526198cb196232425685c7020,
                0xf7b48413443d7490000204182000d51a9024a8e8891d6]))
              (.leaf 9439 0x123c097802c4dfa1ea))
            (.node
              (.leaf 9440 (packHex 0 [
                0x8000000000000002975eec05be526b1a8d652059001bc,
                0x48606002f8a7395df2bd1dcbc10500025ce46fe57872b28c]))
              (.leaf 9441 0x254e8ddcbe9ebd20e))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9442 (packHex 0 [
                0x205d7e,
                0x41fe6c59ca1d64600d4001d922830003cbf091115b378542]))
              (.leaf 9443 (packHex 0 [
                0x300000000001db12083fb315c948cf7c3,
                0xf84f23c38bc5324f4804510cb7b59342c2890cec0228005b,
                0xa45020002c04cad00cc5060d4103000caf7e54fa23152a36])))
            (.node
              (.leaf 9444 0xdb07a1cc1b6e11366)
              (.leaf 9445 0x2000b6fafa33453a9e98e)))
          (.node
            (.node
              (.leaf 9446 0x394186fcf99f1c2ba)
              (.leaf 9447 (packHex 0 [
                0x20,
                0x269ea6b2f2d25d665000085220100027c58556f13ef9d26])))
            (.node
              (.leaf 9448 (packHex 0 [
                0x10000000000044ab535bf3d638ed62c,
                0x98ba55e4c47c68c1d121018000000000000003f80bd2dc17,
                0x6cbae50c0ec0a780322a8c1000487d47dfb3b1d0ea300006,
                0x7c3080004e9f98da8f08abe4008800051d4cf48ede8d4d8e]))
              (.leaf 9449 0x2ed527d94b320c34d2))))
        (.node
          (.node
            (.node
              (.leaf 9450 (packHex 0 [
                0xa0000000000b88f123d560c0aae9c9,
                0xdc041d645c6d709c8d01010000000000000022fe7c0c9313,
                0xc997f25043c0f800607b0c0c0547968d362dc84183c0001d,
                0xb84040022e981ef9b72b29a1c10500026bcedf7e59dacbfe]))
              (.leaf 9451 0x2baf217e0b0055cb2))
            (.node
              (.leaf 9452 (packHex 0 [
                0x100000000000014914f894144,
                0xef4f6c4aeb8787808700582fa3820002728870e7781881c6]))
              (.leaf 9453 (packHex 0 [
                0xc000000000000009a9f7b7b4be,
                0x77de5ce201c0b38038540c08000f84b34ea2d5cd30580007,
                0x304000ad0ef44c2406e228c08300028e9395bcea7a7a50]))))
          (.node
            (.node
              (.leaf 9454 0x24a6d9312164e53c4)
              (.leaf 9455 (packHex 0 [
                0x300000000001bae811578dc8a358b50f7,
                0xcde921c3440487c988041f988d5e4d2cf333991402080053,
                0xa05020009e74a84de7e4401081030003490186ce763c7c62])))
            (.node
              (.leaf 9456 (packHex 0 [
                0x20,
                0xcbac34924c72b58580004101810003070d3bb74f660d8e]))
              (.leaf 9457 0xfd55259f15b48da92)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9458 (packHex 0 [
                0x40,
                0x7495c5903a636974290000f382030002229f69524fbc38f6]))
              (.leaf 9459 0x4c3433484b27f9fa0))
            (.node
              (.leaf 9460 (packHex 0 [
                0xc00000000000000b5f6c6c542b,
                0xf640c1a0a9c0c50041ed0c080006fec59c7eada156700007,
                0xc83040003c88d2733018f80f4083000299225f66f927ad9a]))
              (.leaf 9461 0x100042df366b3d0565d32)))
          (.node
            (.node
              (.leaf 9462 (packHex 0 [
                0x600000000000049cf54e47df2b4eb,
                0xf389e37e22828e81e6388e0802ddbe520d5add9587c8001d,
                0x80402002a96537aef6c2bb574083000431f9ac645f5e5bde]))
              (.leaf 9463 0x2653ddefd44d7e1dc))
            (.node
              (.leaf 9464 (packHex 0 [
                0x400000000000003eded5aab62e8852e4f7d320af00559,
                0xd06020016ce84fcc21ceccc381020007a17946862c06817e]))
              (.leaf 9465 0x69d441fb49db561b8))))
        (.node
          (.node
            (.node
              (.leaf 9466 0x20a1fd5c73bc35508)
              (.leaf 9467 (packHex 0 [
                0x400000000000000216f468b88e82b9e0c885a04a40148,
                0x586020016a9162907ecccfecc102000390c79427112afb72])))
            (.node
              (.leaf 9468 (packHex 0 [
                0x20,
                0x92d432c5230f20d4000039e18100025aaf7f9f06636116]))
              (.leaf 9469 0x100035857ad43d83a1e66)))
          (.node
            (.node
              (.leaf 9470 (packHex 0 [
                0x20,
                0xc512d38b9bf2127b4000512201000cb993fb14127434d6]))
              (.leaf 9471 (packHex 0 [
                0x400000000000000132f558acdf58ffea7c60e04040103,
                0x145020008e9c0ac87172fc970102000fba9b3bd1a40f8606])))
            (.node
              (.leaf 9472 (packHex 0 [
                0x80000000000000160cebd54fc0d8370b68286091403eb,
                0xb0604001c5c0a0d68d41573fc10400098c307c1c9cd0e062]))
              (.leaf 9473 0x160edbe987a751b45a))))))

/-- Kernel-checked Algorithm 1 certificate for `9410 ≤ b ≤ 9473`. -/
theorem certChunk_147_ok : ∃ node : CertNode, verifyNode node 9410 9473 = true :=
  ⟨certChunk_147, by decide⟩

private def certChunk_148 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9474 (packHex 0 [
                0x800000000002514bb2a15fe67c4c36,
                0xa4ed58a3f45fd87d79b900c0000000000000024d09815457,
                0x96eb251683c0898024338a08009226f1b5bd1ad21cb00005,
                0x38304002afe556dd82d0fe2140840010560664ed065de7a2]))
              (.leaf 9475 0x41593e59abfaa2fc6e))
            (.node
              (.leaf 9476 (packHex 0 [
                0x80000000000016447891d651,
                0xc970177f9a7b88509c8070c543810007733eadd70f06c8bc]))
              (.leaf 9477 (packHex 0 [
                0x200000,
                0x1245bfdcfe11b113fc1ba2fb0f211040b2d447020,
                0xa33b97740e196b1a000011a1820002de55fa09dfc3650a]))))
          (.node
            (.node
              (.leaf 9478 0x86dc3934f702d7434)
              (.leaf 9479 (packHex 0 [
                0x10a905,
                0xd17df8ddfdbc36200f400254c28100025b97cc7c9d21fcd2])))
            (.node
              (.leaf 9480 (packHex 0 [
                0x300000000002a643155dffb10586bd5e1,
                0xd9271ec2df03a76188041a9a561bb9b3d5a0aa4c01e00048,
                0x745020006328cf66182f4fccc1030005613c12c6bf89f07e]))
              (.leaf 9481 0x7db70441a477913eba))))
        (.node
          (.node
            (.node
              (.leaf 9482 (packHex 0 [
                0x100000000000000083c720,
                0xee05dc7f4df18fb02b600d4cc3010004b53ec4d03f3638ce]))
              (.leaf 9483 (packHex 0 [
                0x447c256269d11a87c47d402380060,
                0x4c502000e95e58f48349f42ec10200038506e8b187fce174])))
            (.node
              (.leaf 9484 0x175d365980a173a35ce)
              (.leaf 9485 (packHex 0 [
                0xc000000000000060e786ad11cd,
                0x2c2b6867f6411d0079b70c0800731f8aace108a92218000b,
                0xb84040016e158ce73c5c863bc0830002386b24c3e440451a]))))
          (.node
            (.node
              (.leaf 9486 (packHex 0 [
                0x100000000000000029bb4a,
                0x72d3e88cd6745e1024800a02430100072f0065e2ad6df5f2]))
              (.leaf 9487 0x47fb56008f87a1ee6))
            (.node
              (.leaf 9488 (packHex 0 [
                0x20,
                0x48fd715ecc2a4ba90c000998201000796742e9f59f81656]))
              (.leaf 9489 0x427b58fab3411af52e)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9490 (packHex 0 [
                0xc000000000004b2,
                0xc005c22ea793165972426a32044f8488240e140000000000,
                0xa94972ed736256f7948f9c0e98057690c1012adf7530,
                0x99345b2a7300318006958a0c005fc5f69ef9d59713780003,
                0xf8306002428d94696cad80a64106000737591d78d3735ed6]))
              (.leaf 9491 0x29d73e267e33a8d0e))
            (.node
              (.leaf 9492 (packHex 0 [
                0x40000000000000004fc1e686d72276ee4d3c6036c00c5,
                0x6c502000ccc48ffcb303ecad4102000d5b98ab7cc4205976]))
              (.leaf 9493 0x10003d0550c935a560d26)))
          (.node
            (.node
              (.leaf 9494 0x214a904acd522185c)
              (.leaf 9495 (packHex 0 [
                0x300000000011b1771cf70333e4ab07ab4,
                0xa98b22635a04bacd88042d2d7d63948f5b6e1e1c02140056,
                0xc502001293049e5916f5c64c1030003dd0286111a76d804])))
            (.node
              (.leaf 9496 0x217809e86ae6fa5fe)
              (.leaf 9497 0x87945836b1da2ca76))))
        (.node
          (.node
            (.node
              (.leaf 9498 (packHex 0 [
                0x14bc6f,
                0xb1dfe748dbacbee012a00347428100020687be7c7048a9ce]))
              (.leaf 9499 (packHex 0 [
                0x8000000000004455f466b2bc,
                0x917c212783648a60d540bcd543810002d55dee974706c122])))
            (.node
              (.leaf 9500 (packHex 0 [
                0x200000,
                0x20d1fa043a0469a2ebffd97310613000d70287020,
                0x1e41a42baa9e4ef3340001341820002499f4c8aff379142]))
              (.leaf 9501 0x100039554b0042bc1b5a0)))
          (.node
            (.node
              (.leaf 9502 0x54ce2029558c47c33a)
              (.leaf 9503 (packHex 0 [
                0xa000000000006689937c79cd391c3c,
                0xbb5a6ce34449204ff1d1010000000000000004423f6d3352,
                0x25dc5aaa2ec0b38038588c0c016a85c162c0b50209880013,
                0xd84040008cacde0a2a752ef2c1050006e4cd38f56f91d1ca])))
            (.node
              (.leaf 9504 (packHex 0 [
                0x60000000000005df932c29a10a0b2,
                0x4ea9ecee21c27e81d2168e0805d20593d7c863cb07f0001c,
                0xac402000269749156f04d68e408300030f5aac78a96ce81e]))
              (.leaf 9505 (packHex 0 [
                0x20000000,
                0x24a78615ab5e4abd7db18c683040192f11818378a3,
                0x75a2715a4fe60d0006740808004986abb0c81e6dbcd00001,
                0xa4304001f81706792d9eb3b200840002820934edfe50297a])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9506 (packHex 0 [
                0x200000000000c710c2f795c9dc40f5ff7a07bc7,
                0x68aee0d754f20380000000000006689f614a8a8d96f7c052,
                0xf186506a003af20386000000000000000233efadf8246181,
                0x4f8bcd020200811628502445269ef81c4f2115e0008d5102,
                0x18fdd3d9d12d59ec3300009a8610005c3d023ac2ee8483,
                0xa82080010d6ce47dc0a715844088000678d3b68872e1ccaa]))
              (.leaf 9507 (packHex 0 [
                0x80000000000006,
                0xb627d78a7ae48cc7343ffd21f8244818e290e0c667a43980,
                0x522b20a7a88042800ac18a08005c8b84cd3b8e772ed00002,
                0x50304000b96dcd9ff8e56b9f40840032dfce3c532732860c])))
            (.node
              (.leaf 9508 0x54647137569583272)
              (.leaf 9509 0x400043563629e0eb0d0a2)))
          (.node
            (.node
              (.leaf 9510 (packHex 0 [
                0xa000000000003c0fb09763c883f5b2,
                0xc1199522f03f603f0308e10000000000000001b6619b00f6,
                0x3c58d298cc0a0002e938c0c01b22cfd6e69b9bd04780011,
                0x344060044bb494ecb410a375c1050002634a3228a87155a2]))
              (.leaf 9511 0x25b41e03fc00d1e9c))
            (.node
              (.leaf 9512 (packHex 0 [
                0xc0000000000009d32537793e0eb31,
                0x3ef078122542da0247350e100a3bdebd6f7718806e580021,
                0x4c40600114e909898e548e4ec086000f7c37882615278b36]))
              (.leaf 9513 (packHex 0 [
                0x100000000000001de4bf10,
                0x58b492b29846a5f055e02981a301000464d0afd6a64a9a16])))))
        (.node
          (.node
            (.node
              (.leaf 9514 0x2ee84a3607d417bd6)
              (.leaf 9515 (packHex 0 [
                0x200000,
                0x864349d54e8eaa83268ca1f0d60e58086a587020,
                0x71f3a5a6b9f2f017500000f4182000adce363bf839bfa2e])))
            (.node
              (.leaf 9516 (packHex 0 [
                0x140000000000,
                0x22aa5dfdf5798a883ff0363c18600cd2a0c10902db4966,
                0xfc2c06e090804a800d080a0c003c46c6d2fd7622c4e00006,
                0x9c3060043b7bccc04059d95b41050002e76ea51570722eac]))
              (.leaf 9517 0x200054294a565d10b7446)))
          (.node
            (.node
              (.leaf 9518 0x64ca061b5b6ec77a6)
              (.leaf 9519 (packHex 0 [
                0x1fcafa,
                0x8c24c4b9f293e1201da00710a2810003c5c6712324af30a2])))
            (.node
              (.leaf 9520 (packHex 0 [
                0x200000,
                0x5b5769fd97e389e2056cc130d40e1c082e607020,
                0x29dceddd64bd9cfe40000f01820002a55d4801e3cdcf64]))
              (.leaf 9521 0x360dabdb859fb7748)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9522 (packHex 0 [
                0x10000000000000032cf4d6,
                0xb0cc02fa408674303a6015ce2301000322f50cb9907eaba2]))
              (.leaf 9523 (packHex 0 [
                0x400000000000000425b395052385741c9bb4a0658022a,
                0x406020002ede7eccc716d1fe810200365fbe25c684814a26])))
            (.node
              (.leaf 9524 0x1c575ca35ea3a1ccf0)
              (.leaf 9525 (packHex 0 [
                0x6000000000001b726f939c15fe855,
                0xb04aba4a2c43a3036a128e080a3b80a43e0f71bcd680002b,
                0x9c402001a36165aed64364b601030007dc3675032f2e48aa]))))
          (.node
            (.node
              (.leaf 9526 (packHex 0 [
                0x80000000000091151895eeda,
                0xd4821150823289f0c820a9da8381000ab60b0128c6f8a03a]))
              (.leaf 9527 (packHex 0 [
                0x200000,
                0x7460066616192a8dc711be1cd1ca29b431c2388020,
                0x1afecaf1f740590e2800025218200125de09585a62cbaaa])))
            (.node
              (.leaf 9528 (packHex 0 [
                0x20,
                0xe57d4936e4de237344000b262010004c5dda6ed5eea7dfa]))
              (.leaf 9529 0x20a2b8f9c6e1fe9c4))))
        (.node
          (.node
            (.node
              (.leaf 9530 (packHex 0 [
                0x200000000000005207a2c6,
                0xde65c7e1141bc7f05e40307a03020003078f2ceccb7cc716]))
              (.leaf 9531 0x35d15269e4ff78b7e))
            (.node
              (.leaf 9532 0x100094c9a19098e204714)
              (.leaf 9533 0x300055c4c9e7b7e079e76)))
          (.node
            (.node
              (.leaf 9534 (packHex 0 [
                0x20,
                0x4a5cd6ad33527858c00031c1810007e26f3add00ffd506]))
              (.leaf 9535 0x25413e1d617d8e488))
            (.node
              (.leaf 9536 0x10002f2a31c53362e27e6)
              (.leaf 9537 (packHex 0 [
                0x20,
                0x46e18836ed65dcf80c00017022010005974c282fd4347562])))))))

/-- Kernel-checked Algorithm 1 certificate for `9474 ≤ b ≤ 9537`. -/
theorem certChunk_148_ok : ∃ node : CertNode, verifyNode node 9474 9537 = true :=
  ⟨certChunk_148, by decide⟩

private def certChunk_149 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9538 0x2c77314b831126906)
              (.leaf 9539 (packHex 0 [
                0x800000000026a2d5fdf847cb750ae8,
                0xdca38aa3f860507e7af900c0000000000000013ec9569d4c,
                0x182d0b2548408a0024688a0800291120023ec6bfedb80005,
                0x3c30400082458a6b2b552a88c08400032efd46f59b041bc6])))
            (.node
              (.leaf 9540 (packHex 0 [
                0x40000000000000046665f1a8eb1c4830e3b2605c801d9,
                0x846020012ca8efb678b03ca20102000528c37d9d30cc83ce]))
              (.leaf 9541 0x100028e60211727efc5a6)))
          (.node
            (.node
              (.leaf 9542 (packHex 0 [
                0x100000000000000074a7f9,
                0x8b29f103bfcc02702f600f6fe301000508fcc8267b30ea6e]))
              (.leaf 9543 (packHex 0 [
                0x80000000000060162025913a,
                0xf9bab2f555ce8ce11ee135a1e381000aa834122d6bd71cb6])))
            (.node
              (.leaf 9544 (packHex 0 [
                0x18175e,
                0xa5f8707e97985a0172004ab0281000a5529341ff41e9a6e]))
              (.leaf 9545 (packHex 0 [
                0x8000000000314b1e16533746,
                0xc08fbe442fe890418e4216d74401000644adb20fc86dc3e2])))))
        (.node
          (.node
            (.node
              (.leaf 9546 (packHex 0 [
                0x113042,
                0xf9ea5b1b2ced6a20106002a042810002e7fe76844993f454]))
              (.leaf 9547 0x78dd691e7d7363aab4))
            (.node
              (.leaf 9548 (packHex 0 [
                0x18000000000000062c46a8389ef,
                0x29e80a9327c0fc0063320c10000f9b16f5d3913b8488000a,
                0x38408002d32e9a164aa71ad4c087000aa6670d126ae238de]))
              (.leaf 9549 0x2771157d188108950)))
          (.node
            (.node
              (.leaf 9550 (packHex 0 [
                0x20,
                0x2d9a08c2087a72fa280005dc20100026237a013a81fa62a]))
              (.leaf 9551 (packHex 0 [
                0x20,
                0xaa007815fee77be2c00062a20100028cdb042697d5751e])))
            (.node
              (.leaf 9552 (packHex 0 [
                0x20,
                0x6065fc55cb3581434c0008442010007212507f5c1891832]))
              (.leaf 9553 (packHex 0 [
                0x400000,
                0x1aa033f4827302efd3d823a1318220dc2175ac7040,
                0x2f4d271d08b493b4040001e618400065fdb8c7a531180ea]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9554 (packHex 0 [
                0x80000000000001,
                0x4ebea894dd69ad5782aebb61a01b900fbb90e0c1fe55f2e2,
                0x377003c8b080360007a00a080048be786914294418e80001,
                0xd8304000f28c7d9dec803dd90084000ec5e4d613d9d22820]))
              (.leaf 9555 (packHex 0 [
                0x1c00000000000961978b42e15c3cd9fccca84c6,
                0x588c60954c21c30000000000000105b8f213df696dcc823c,
                0x6b8250010347182ad18cbbe4e1472d8814f009c001c24142,
                0x665973c3f54a3ca3190001868810015b7347e4144da49b,
                0xc8208001d8ef19f53ad17c69008700084d2b84e327ced016])))
            (.node
              (.leaf 9556 0x3434e884371c55270)
              (.leaf 9557 0x1000a0af70a96f47ef946)))
          (.node
            (.node
              (.leaf 9558 (packHex 0 [
                0x1000000000000008eff9b4,
                0x48f41fac7efbf9504a202087e301000830daef4425654226]))
              (.leaf 9559 (packHex 0 [
                0x20,
                0x4fd883a722bf40ff59c0015b4201000239de4841982eac56])))
            (.node
              (.leaf 9560 (packHex 0 [
                0x80000000000014,
                0xa498af310c1d0235bd3a98628432e82bbac8e0e36f8aaa65,
                0x79aba1a107805580106a0a080004c8fb4267d4f778180003,
                0x143040004c6314f898a4ffb4c08400055e8bf0b25fc75466]))
              (.leaf 9561 0x3d17f5728e2ab42d0))))
        (.node
          (.node
            (.node
              (.leaf 9562 0x413f29eb94daa951e)
              (.leaf 9563 (packHex 0 [
                0x8000000000003a3913cd251b,
                0x460e05ec77278950b700926a23810003fc1c07502a11766a])))
            (.node
              (.leaf 9564 0x1001d1c996dd27bc881a8)
              (.leaf 9565 (packHex 0 [
                0x60000000000000003caa95,
                0x6c2429ab21e052b02a200cabc308000c36327d75c1833aaa]))))
          (.node
            (.node
              (.leaf 9566 0x681491872451429aa)
              (.leaf 9567 (packHex 0 [
                0x1839da,
                0x3f750d042fca3c4020000809a2810005c55a3d233df91986])))
            (.node
              (.leaf 9568 (packHex 0 [
                0x600000000000117067b36c91ea6db,
                0x51d212f6278318029b5c8e0805e4d94a83d5ac660e380024,
                0x6c402000c73b0b4c84dfeac28083000785b1d1339775a68e]))
              (.leaf 9569 0x4e793e91e5e5afb56))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9570 (packHex 0 [
                0xc000000000000064751f56f160,
                0x636aae2ab6c13a008f0f0c0800427637c8e5a0060418000d,
                0xc404001591920cdd78a58bd00830006ea421d6ef5eb48d8]))
              (.leaf 9571 0x9925b9e7ebad978c6))
            (.node
              (.leaf 9572 0x1000591367085ae076ada)
              (.leaf 9573 0x1000431b2c64c0090ec62)))
          (.node
            (.node
              (.leaf 9574 0x2874933f97428912a)
              (.leaf 9575 (packHex 0 [
                0x106523,
                0x7c0ab11a8b7409600de001fd028100025f0b28f878202d8a])))
            (.node
              (.leaf 9576 (packHex 0 [
                0x180000000000,
                0xe6515b074d72b27383baac1c3f0489031b7f1c28000000,
                0xe73f71efe825ba8480b9381110047a014200c829,
                0x98f08d1a53449a000339080c0020a821c9de48fd02d80002,
                0x5030600008df74174f609cf80086000cb54741333d86baba]))
              (.leaf 9577 0x2a13d7909c50ca6da))))
        (.node
          (.node
            (.node
              (.leaf 9578 (packHex 0 [
                0x8000000000000020552ad7b48b2eda5b0c1b60954041c,
                0x88604005e94ab7780ed6e300c1040006093a1098041b416a]))
              (.leaf 9579 (packHex 0 [
                0x20,
                0x271d0e687dcda4973c000708201002818db8f571d69c252])))
            (.node
              (.leaf 9580 (packHex 0 [
                0x800000000002575878275230,
                0x45c3ed6a6ff78cf1212139a703810007f22bd83aecd3cd0e]))
              (.leaf 9581 (packHex 0 [
                0xc00000000000008e5ad1c284b3,
                0x50dacc6b23416900b4880c0801a14ead33dffcfd44a8000f,
                0x3c404000c4705ca3660ed94fc083005bc5c7c8cc9ba52478]))))
          (.node
            (.node
              (.leaf 9582 (packHex 0 [
                0x1000000000000010b29b3b,
                0xe3d26a77709b08b043001b6a43010003f3d9281a1b805c92]))
              (.leaf 9583 0x24890801574ad12d0))
            (.node
              (.leaf 9584 0x609613baef34cf5aac4)
              (.leaf 9585 0x535e2048284e87eac)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9586 (packHex 0 [
                0x214388,
                0x471649a56de0bdc00ec00238628300064d87fcc0d2c649b2]))
              (.leaf 9587 0x900d709d661211294))
            (.node
              (.leaf 9588 (packHex 0 [
                0x800000000000ba9cc271c123986f3d,
                0xd54835a33047104c3610e0c000000000000000a238b46a1f,
                0x28417d163bc06e0018e50a08001eed0afaeb838a3dd80004,
                0x10304000922b439ff3d436e0c08400051c35b2c98b46af84]))
              (.leaf 9589 0x1001f9e30f675711d143e)))
          (.node
            (.node
              (.leaf 9590 (packHex 0 [
                0xc00000000000dbf,
                0xbe475eb6e9c63f7763e2323945368638ef90140000000000,
                0x15de016e33ac5d938f91f641120071cf0c10afe1576b3,
                0x58b648086f00380008218a0c00c2bb12e6afa222b0a00004,
                0xa4306001f6d3f41a344db891410600073d645a9d4b847434]))
              (.leaf 9591 (packHex 0 [
                0x20,
                0x2425cad56b210d2a16400137e2010002147fb40a069c716c])))
            (.node
              (.leaf 9592 (packHex 0 [
                0x1000000000000001fbfe45,
                0x5e1bd79c6974e3b03e2018360301020472377cf284d2b742]))
              (.leaf 9593 0x100083c3ec4cc7185cdc6))))
        (.node
          (.node
            (.node
              (.leaf 9594 (packHex 0 [
                0x1057c3,
                0xf9a60e011b7ac8e00d8001e9e281000c67b662f0d858a332]))
              (.leaf 9595 (packHex 0 [
                0x200000,
                0x1fe7d57b54ed1db533b1f68f0e20f9409a7a47020,
                0x5643754fc4fa863d140001041820005b37a21bfad3c1410])))
            (.node
              (.leaf 9596 (packHex 0 [
                0x83571a996d88589aaaadc02c00089,
                0x38506013a0af27e2408111f9c1050005337096dbbec2bca2]))
              (.leaf 9597 (packHex 0 [
                0xa000000000001c3ad6be84c926bf37,
                0xe0f4ee61e422401697f0e100000000000000028acb144980,
                0x3fa37b1e54406180147f0a0c000b30d31b18bda484680009,
                0x4c40600099045b4a1e729b5bc1050006091aec559a4a4190]))))
          (.node
            (.node
              (.leaf 9598 0x46393d50d92d57570)
              (.leaf 9599 0xf38b156f900265602))
            (.node
              (.leaf 9600 (packHex 0 [
                0x14000000000012839e2a06e64f56952,
                0x31774da2d43bf8396e08e2000000000000000373e842d709,
                0x111347d0e04099002b3b0c18007ef40969cb1964eac00010,
                0x4440a00027b8a4bc0b32b1c2410b00953955b0574065caa0]))
              (.leaf 9601 0xdb76cb98773293e6a))))))

/-- Kernel-checked Algorithm 1 certificate for `9538 ≤ b ≤ 9601`. -/
theorem certChunk_149_ok : ∃ node : CertNode, verifyNode node 9538 9601 = true :=
  ⟨certChunk_149, by decide⟩

private def certChunk_150 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9602 (packHex 0 [
                0x140000,
                0x1d7dd257f368b4855212ed3278c948efe16cb512020,
                0x95502db1b8e6229e37cdcb821500d9e5181,
                0x8160bd8d76dbb7be9d46000411080800040962167fff069b,
                0x20400084b980e694b826f84085000bdd2f97e35f83d7e2]))
              (.leaf 9603 (packHex 0 [
                0x2400000000001303db34a7ef,
                0x6f58999fb8d924728a6f0c758d20400000000000003200f6,
                0xfa1a96786fa3410e486c0742044a30387000000000000000,
                0x958afa1af6f0b899be211028600bd0e3060dc333d894a824,
                0xbfb67600e000208c2850056469f83f034ccf2360002cd102,
                0x8000e9adc518bdb6be0800003d8614002a08aa82440a371e,
                0xf020a00175de0aba4a970a53c0890027766b04d60dc6cffa])))
            (.node
              (.leaf 9604 0)
              (.leaf 9605 (packHex 0 [
                0x100000000000002,
                0x2a4e2fd00c773fab06e138a1b01d08112938e1817c40fe57,
                0x9282943dfe80380008230a140073e9949d668c0e8d780001,
                0xec30a001c1a6bddfbc360b5d80890003defcf797c3c1a1da]))))
          (.node
            (.node
              (.leaf 9606 (packHex 0 [
                0x100000000000000284640933378,
                0x2c98ca04e0c10a806cf88c0c00805c3a4bc3d36784b80020,
                0x8c40400596950f880b9da25f4104000243f10f7d3b284c1a]))
              (.leaf 9607 0x6961be5d2f5c8e2344))
            (.node
              (.leaf 9608 (packHex 0 [
                0x14000000000006d33317139b564d5d6,
                0x6d2ba822d43bf8397630e200000000000000072465113fa2,
                0xcb5abf52974099002b3f8c18009f19fb2e05f5d2c8080010,
                0x4440c0052452f4e2c695b432c10a0003e230aa66f9022ee6]))
              (.leaf 9609 0x3327b74f9d48404b2))))
        (.node
          (.node
            (.node
              (.leaf 9610 0x27b20a2a94225e7ae)
              (.leaf 9611 (packHex 0 [
                0xa0000000000003dd99278e3cd21e83,
                0x8425f9e1e42248169d90e1000000000000000066b4961fde,
                0xd482f8bdb0c0620014828a0c012ac4690c04f8b907880009,
                0x4c4060013df2ede3d34177a8c1050007cf05854596be930c])))
            (.node
              (.leaf 9612 (packHex 0 [
                0x8cc34eac94fc14f1e922c02c00089,
                0x5450600087ab2afe30dc2d34410500088c62f4e06d6a5aa2]))
              (.leaf 9613 0x10003430bb000853e5366)))
          (.node
            (.node
              (.leaf 9614 (packHex 0 [
                0x400000000000000a30501f103cabcdfb8cbae092403f7,
                0x6c602000b3767fb85d7eeba5010200042893cb78f62cee8c]))
              (.leaf 9615 (packHex 0 [
                0x10a3cc,
                0x43f7e07cd19950e00f60025ee28100037e5c201eab1824d8])))
            (.node
              (.leaf 9616 0x69d487c298e5241da)
              (.leaf 9617 0x10d335a8935296d142)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9618 (packHex 0 [
                0xc000000000029da,
                0x4778deb7cc647aae6aabca398538863ccf90140000000000,
                0x7053a4ff74a20bb9cff56e41120072078c104fe7aa963,
                0xfa3615e10800380008248a0c0829dc6f9c3d6c83f4f80004,
                0xa43060013ecfbd03d50cccf101060004192a4d87feb8e658]))
              (.leaf 9619 0x2705d20b5ef12173c))
            (.node
              (.leaf 9620 (packHex 0 [
                0x400000,
                0x8f4f5a3fe98803a9af8eb980b19a23982636287040,
                0xc7e9a168dd3851d4400020818400056db82460440bfabe]))
              (.leaf 9621 0x100033075f1f0007b3746)))
          (.node
            (.node
              (.leaf 9622 0x607c8b3566bb954f2)
              (.leaf 9623 0x24d3d6b8008a36b5be))
            (.node
              (.leaf 9624 (packHex 0 [
                0x20,
                0x8368a033f79d10a8f4000b7420100056f2eb07d3c9a05f2]))
              (.leaf 9625 0x3fc4248c1ef209efe))))
        (.node
          (.node
            (.node
              (.leaf 9626 0x2340d9d87578e2f5e)
              (.leaf 9627 (packHex 0 [
                0x10000000000000008f2a13,
                0x111e72a62eaebcd026a00afc23010012f06c1ce15b13da76])))
            (.node
              (.leaf 9628 (packHex 0 [
                0x200000,
                0x16cc473c83e0a7082a30bb1f9b1aa25b02a0b248020,
                0x485d55be312f4b53c000222182000caf298ae2875e5e2e]))
              (.leaf 9629 0x10015ef1bdd73c719640c)))
          (.node
            (.node
              (.leaf 9630 (packHex 0 [
                0x3000000000002753101b000a7b4a97593,
                0x1ced19e2408270414704143c73d7b3e80fd60d9401980037,
                0x48502001fcfb184e89d8a9034103007b778d1a71a73404f2]))
              (.leaf 9631 0x5753c5fca74f0e044))
            (.node
              (.leaf 9632 (packHex 0 [
                0x180000000000,
                0x4a3adff780bd4d1337c192bc3f848c031f5f1c28000000,
                0x17f8e919a3740a80c193181120047e7142004022,
                0x39edfa03a068a900033b880c002bf935e592ddcbf3480002,
                0x5030600069acc7e9949ed5a800860002f574bdbb3f0b6ad2]))
              (.leaf 9633 (packHex 0 [
                0x10000000000000084a997b,
                0x56bcce0f9b1471704a002062a30100022f81f5d2fbf82ae2])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9634 (packHex 0 [
                0x8000000000000006ce6b7adce182cce1c0166077002d2,
                0x2460400057486feef35aaa2881050266bfe09797a875c4e8]))
              (.leaf 9635 (packHex 0 [
                0x60000000000003e80a3125fb527f0,
                0xaee4372e1bc1e481268a0e08011d2194d331eceb4c180015,
                0x1840400161a66040e737dd154083005a4d29a8c92d3ba3f0])))
            (.node
              (.leaf 9636 (packHex 0 [
                0x10cb82,
                0x7d5f6ad0b3ff3360100002874281000267d44fc790c563a2]))
              (.leaf 9637 0x2dd1d31910a5be07e)))
          (.node
            (.node
              (.leaf 9638 (packHex 0 [
                0x20,
                0xe7fc33521888513fd40009ce20100048100aff1ca42a3ca]))
              (.leaf 9639 (packHex 0 [
                0x11a7e0,
                0xbdbb6246d16ddc011e0030c4281000573ed82fc6b3b8610])))
            (.node
              (.leaf 9640 (packHex 0 [
                0x800000000000cf28244600e9e607cd,
                0x810422633046984b6680e0c00000000000000078722421dd,
                0x673377476fc06d8018b08a08003bb585909d66e53cb80004,
                0x8304001423b591dbe8619a1c0840009f8f96c75fa7c8784]))
              (.leaf 9641 0x47bde12352be2e2de))))
        (.node
          (.node
            (.node
              (.leaf 9642 (packHex 0 [
                0x10000000000000001ae2a9,
                0x5616695c252077701c80069882810002af5e6dcf89170b9e]))
              (.leaf 9643 0xb3f7587bc21c1cffc))
            (.node
              (.leaf 9644 0x1000532b1ccd4e2147336)
              (.leaf 9645 (packHex 0 [
                0x480e4d42d12e80e55dd9c033c00b3,
                0xec502000f0891164093d522541020003a389836cc4147808]))))
          (.node
            (.node
              (.leaf 9646 (packHex 0 [
                0x1000000000000024bf3177,
                0xfad61d655fa82c305e6030972301000bc3c093ddb00be5c2]))
              (.leaf 9647 (packHex 0 [
                0x1000000000000000f3d157,
                0x22c5b05db73349b0246009f04301000223fafe98728c3ff2])))
            (.node
              (.leaf 9648 (packHex 0 [
                0x200000,
                0x1ccf9e9c1296535f56e46d3ad1701ea01dc1887020,
                0x1b6b7aae5f79b198fc0001ca1820007dfb3143816d258ac]))
              (.leaf 9649 0x25a5066079661376e)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9650 (packHex 0 [
                0x20,
                0x10d5a954e3f65646e800031c18100058f401bda5e6eddc6]))
              (.leaf 9651 (packHex 0 [
                0x20,
                0x22679ff2023995a2c000338181000894fa6063a326a04a])))
            (.node
              (.leaf 9652 0x39381b58237213c7a)
              (.leaf 9653 (packHex 0 [
                0x1c00000000001d181f1d51c2997c753d6ae9f46,
                0x608d3096d421c300000000000000a235e546334bf7226c9b,
                0x5d825301057e182b3889a4502a1e5919264009d001c55142,
                0x46d7032a49a5e740e000188881000756fd19e1c3a59b9,
                0x8208000670eac4002304d05c0870003e86329c513bb55d2]))))
          (.node
            (.node
              (.leaf 9654 (packHex 0 [
                0x20,
                0x2848f5bccfaf80fa5c0009402010002eac145ba488688c2]))
              (.leaf 9655 0x7595baf72c45e47b2))
            (.node
              (.leaf 9656 (packHex 0 [
                0x20,
                0x824d2f3656775e0140004f220100070d5b1edc4f521988]))
              (.leaf 9657 (packHex 0 [
                0x800000000000ab07eac45459,
                0xedad8af4505b8b00e700d7b6038100041a21ba9299d47dec])))))
        (.node
          (.node
            (.node
              (.leaf 9658 0x1eed6c9d50fe1c589dc)
              (.leaf 9659 (packHex 0 [
                0xc0000000000001c5f548ebad64,
                0x2e1c30edd7c17c00c4890c080055c30e20f8a89ccb780010,
                0x1c4020003bf22a9350bdfd1f8083000f6c7b6cc8da15c33a])))
            (.node
              (.leaf 9660 (packHex 0 [
                0x180000000000000341e72e7549e,
                0xcbe837d14c40fd80642a0c10007cf441a431c5373388000a,
                0x484080023a07c8a7027455c7c087000205cb5afe573f2fda]))
              (.leaf 9661 0x53d83f1230edf0954)))
          (.node
            (.node
              (.leaf 9662 0x263b58943b5f2bbc2)
              (.leaf 9663 (packHex 0 [
                0x800000000005867cebc27d3f,
                0x8f010dc915d78fa178a1e73f0401000de7cd610089614a62])))
            (.node
              (.leaf 9664 (packHex 0 [
                0x8000000000000e63d1213bb3,
                0xeed920c9f89d8890a32078ed238100052863f989b7a24896]))
              (.leaf 9665 (packHex 0 [
                0x100000000000c320149adc41f,
                0x73499451fad192e1e9e2f34ec40200c850dc672c80a88f82])))))))

/-- Kernel-checked Algorithm 1 certificate for `9602 ≤ b ≤ 9665`. -/
theorem certChunk_150_ok : ∃ node : CertNode, verifyNode node 9602 9665 = true :=
  ⟨certChunk_150, by decide⟩

private def certChunk_151 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9666 (packHex 0 [
                0x300000000000814e00cf5daf0cf9cf415,
                0x66d11bc27dc2e25288043634718e474f612d973401b4003d,
                0xd05020002fbb534e958dd1efc1030002839aa550e57e059a]))
              (.leaf 9667 0x2c9ef5252e9f1b52a))
            (.node
              (.leaf 9668 0x10008dbb2cd57f04114c4)
              (.leaf 9669 (packHex 0 [
                0xc00000000000000021598c38076628cab858e02dc0093,
                0x4c508001a44c1fa6f9bbe09501080002f20892c25609179e]))))
          (.node
            (.node
              (.leaf 9670 (packHex 0 [
                0x80000000000060,
                0x4b3321607f4be22645d768625c2eb025dfa8e0e8c3e3bc59,
                0x8b3fac58258050000eba8a08004b8ada9f08987a34400002,
                0xdc304000efc29aeb8aeb89bd8084000331f5d7991230f566]))
              (.leaf 9671 0x246f2ccb56efa1196))
            (.node
              (.leaf 9672 (packHex 0 [
                0x800000000000f2e68c3c632dfadc6d,
                0xab775823684d885825e100c000000000000000505ea97add,
                0x407146bf4b4075801bc18a08003aa5245619d83062380004,
                0x5c3040007c5908fc2b84ebb040840002776b457ad446811a]))
              (.leaf 9673 0x1003fae28efda5ae2ac6e))))
        (.node
          (.node
            (.node
              (.leaf 9674 (packHex 0 [
                0x800000000003924c64ce58a3,
                0xdd59866d0e958f2166a1c12dc4010005abb52e039c8460dc]))
              (.leaf 9675 (packHex 0 [
                0x20,
                0x568bca3570a4ec5dc0005e42010002c5b2fbd36cc20b86])))
            (.node
              (.leaf 9676 (packHex 0 [
                0xa0000000000005343e09b757b27b1b,
                0xceb5c8a20024d0197c50e100000000000000012a55c0c45f,
                0x86c9b28257c0678016900a0c006bb3fa23894cf846880009,
                0xfc406001becc5608f00882840105000401f1b9ff9eb33cee]))
              (.leaf 9677 0x20004de162e8ff8ba51f8)))
          (.node
            (.node
              (.leaf 9678 (packHex 0 [
                0x80000000000090304d74818f,
                0xb7336b186e218af0e460d3a8a38100176b86970357aa8f16]))
              (.leaf 9679 0x2b5b6279c1875f41a))
            (.node
              (.leaf 9680 (packHex 0 [
                0x600000000000022542ae16643d5f7,
                0xfe370e6e1f82408189908e080211884b83cea14b86180019,
                0x98404002ac6a50ba943ed58b00830003093f89d8526a1066]))
              (.leaf 9681 0xc0b92cc87f6852298)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9682 (packHex 0 [
                0x100000000000000bfea1d1,
                0x785b9482552d9f9048a01f68c3010005a9ce8f15586866fc]))
              (.leaf 9683 (packHex 0 [
                0x12b240,
                0xdf671144ed43e220120003188281000593eeeeac5441dfec])))
            (.node
              (.leaf 9684 (packHex 0 [
                0x400000000000005d73e51789f95999feb53e20ae80553,
                0xc460200339dbf355e7fdfe45410200026a4f57bafc070c8c]))
              (.leaf 9685 0x30006b40029be139b775a)))
          (.node
            (.node
              (.leaf 9686 (packHex 0 [
                0x8000000000050a0786fa9389,
                0xf9e191b976798cd11dc13381638100028c9d504e18d12c62]))
              (.leaf 9687 (packHex 0 [
                0x20,
                0xd41cb79a80ffe5fc4c000c7e201000278d2f32441b06a9e])))
            (.node
              (.leaf 9688 (packHex 0 [
                0x13cdee,
                0x664f4dec4a201e80146003c7e2810002dea0f316d3923a56]))
              (.leaf 9689 0x40c80a657852d72da))))
        (.node
          (.node
            (.node
              (.leaf 9690 (packHex 0 [
                0xc0000000000000cad27dc3e8c7,
                0xc1d8474657c136008be88c0801ba8605538bc2fbc460000c,
                0xd840400051e6635fb973571540830002ab7542240abf8246]))
              (.leaf 9691 (packHex 0 [
                0x800000000000a43a7f67b08f,
                0x52c0e8b9d9918d0123413da10381000208ff9af0f7077268])))
            (.node
              (.leaf 9692 0x100189ea77b758b9367c0)
              (.leaf 9693 (packHex 0 [
                0x4000000000000000591ec010bc156c6ad46ee03a800dc,
                0x7c502002ce130c50e8cb38e841020004733243d5a455cdf2]))))
          (.node
            (.node
              (.leaf 9694 0x285664635425cebee)
              (.leaf 9695 (packHex 0 [
                0x200000,
                0x10426f918332822a938c42a1314c1aa8179bb87020,
                0x94186acbea621f230000198182000ab97ca62ee373d546])))
            (.node
              (.leaf 9696 (packHex 0 [
                0x2000000000000000de67e4,
                0xd9eb703e7f82585024e00a2ba302002d006e23af9535e06a]))
              (.leaf 9697 0x3835c357484465a74))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9698 (packHex 0 [
                0x400000,
                0x78671311885f62edfdf245e0f180206c20ba007040,
                0x7210579fcd462e4e40001e0184000539fd20d673afb7e2]))
              (.leaf 9699 (packHex 0 [
                0x10000000000000202ed114,
                0xb58aa1c4eb8918f06040323663010007729e8ce42ff07bba])))
            (.node
              (.leaf 9700 0x1000355e8fd25014045f4)
              (.leaf 9701 (packHex 0 [
                0x300000000000001aec06d9,
                0x689e5c5b70a840f04a002069a303000252eadd7f34ef5542]))))
          (.node
            (.node
              (.leaf 9702 (packHex 0 [
                0x200000000001aa068484a950f35630810b901c7,
                0x80b160dc85320380000000000002db23f0f0bb06be0cd0c2,
                0x1086606b403c292386000000000000001ba050d97126b6f0,
                0xd5ec29020600834c285037b4e3990fa04ed34f00008f4102,
                0x4b8b8358e763e327c800009c06100004829afeaaffedad,
                0x78208000bcf9804aff689b67c088001a1281c17c0f6a1a46]))
              (.leaf 9703 0x23a837a9ebc588222))
            (.node
              (.leaf 9704 (packHex 0 [
                0x200000000000000fa4b30a,
                0xab700e1e3f1a36304de02341230200045d555be1643aebce]))
              (.leaf 9705 (packHex 0 [
                0x800000000000423b29baed42,
                0x63ef5ee6beeb8a00caa0ad67438100029418475c616fdee6])))))
        (.node
          (.node
            (.node
              (.leaf 9706 0x3859fab489bc4c0c6)
              (.leaf 9707 (packHex 0 [
                0x1000000000000000115388,
                0x74d2bb3541d98701520040b02810005ac76f40f8b699a5e])))
            (.node
              (.leaf 9708 (packHex 0 [
                0x20000000000000050c13ac,
                0xc0cc4692bcc48e503f0018c2a30200069b44f330bf3b481c]))
              (.leaf 9709 (packHex 0 [
                0x20,
                0x1f1dd287ac8a61bcee8000edc20100115409cdc3300527fe]))))
          (.node
            (.node
              (.leaf 9710 (packHex 0 [
                0x4e90a11a2605afaca6f34031400a6,
                0x10502002987a452bfe13829ac102000269f9b7e4d59a7706]))
              (.leaf 9711 (packHex 0 [
                0x100000000000001b8443af,
                0x3c5034637ed14b042001ace230100088dc64c4e204c5b3a])))
            (.node
              (.leaf 9712 0x15a0572bd60097b182)
              (.leaf 9713 0x3d74b2b5ac341d5fe)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9714 0x38035c7861dea5a1a)
              (.leaf 9715 (packHex 0 [
                0x100000000000000083a82f,
                0xa5fb54514e3136b039a0156503010003604b70cdce9a17ec])))
            (.node
              (.leaf 9716 (packHex 0 [
                0x40000000000000002c6b0293667b4e5dd8496037400c9,
                0x4c50200051ab587e75745756c10200023a07fb34729078d6]))
              (.leaf 9717 (packHex 0 [
                0x300000000000000f0dfec2,
                0xf02b8243b71b403043401bab430300037a9f6d90e9e777d2]))))
          (.node
            (.node
              (.leaf 9718 (packHex 0 [
                0x20,
                0xa8f8fe382185a4fa00003361810002ad866a5b89b07a26]))
              (.leaf 9719 0xdf9e7458c565f1c34))
            (.node
              (.leaf 9720 (packHex 0 [
                0x20,
                0x1f36f4c8b133ca61140008f2201000568f92d51f64f5d84]))
              (.leaf 9721 0x155231c8ca4bb17692))))
        (.node
          (.node
            (.node
              (.leaf 9722 (packHex 0 [
                0x180000000000000f5cc83840f34,
                0xe91499d132418680cd820c100171e0506f4ea61ec7200010,
                0x984080018b53a4241ea61b86c0870005dc83014e3f7d8326]))
              (.leaf 9723 (packHex 0 [
                0x4d732c81697886e2c87d002840077,
                0x38502000e9271a2dc29d2275c1020004d34a41e5ea5f1716])))
            (.node
              (.leaf 9724 0x10004671dc963239b3212)
              (.leaf 9725 (packHex 0 [
                0x600000000000a6f6167cbe8eed7bc4bca,
                0x140b1b0266c2b6cc0808062d0dbdde626f8e63e001a8003b,
                0x5450600166cd6f0c9874dcb7c106004322d6a87dbad5d44e]))))
          (.node
            (.node
              (.leaf 9726 (packHex 0 [
                0x8000000000000a7a68e6f749,
                0x647aa4762e586f078c04936e381000572205ed71f02743c]))
              (.leaf 9727 0x724a44451f12283ba))
            (.node
              (.leaf 9728 (packHex 0 [
                0x259d12,
                0x4940e4993971838018600519028200023ed6bf45de9167de]))
              (.leaf 9729 (packHex 0 [
                0x800000000001c992ecbfaf3b,
                0x8a4f8f98c3878f016361ba48840100024dfdc5dcc4f54e68])))))))

/-- Kernel-checked Algorithm 1 certificate for `9666 ≤ b ≤ 9729`. -/
theorem certChunk_151_ok : ∃ node : CertNode, verifyNode node 9666 9729 = true :=
  ⟨certChunk_151, by decide⟩

end Papers.arxiv_2406_06191

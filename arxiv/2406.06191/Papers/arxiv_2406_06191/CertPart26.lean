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
# Algorithm 1 Kernel-Checked Certificate Part 26 (`5890 ≤ b ≤ 6209`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`5890 ≤ b ≤ 6209`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_092 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5890 (packHex 0 [
                0x117f07,
                0xbf554df86039a92010e002c22281000379d3339a069e19b8]))
              (.leaf 5891 (packHex 0 [
                0x80000000000003195e7214e2,
                0xc2fb0ed6b1f48770850055fee381000254cd337a3daf4766])))
            (.node
              (.leaf 5892 (packHex 0 [
                0x20,
                0x1aaab75816888f485b400100a2010002e10fac458b3dc50e]))
              (.leaf 5893 (packHex 0 [
                0x200000,
                0xcb0017e43aae0c0a874208abb21c348449118c8020,
                0x190388b03bfb0419ac0002ee18200057437da0fc9604342]))))
          (.node
            (.node
              (.leaf 5894 (packHex 0 [
                0x8000000000000739120d6453,
                0x5500019978b387e09060629623810009357cf9289f111608]))
              (.leaf 5895 (packHex 0 [
                0x200000,
                0x68ad629c88336ec9f0ae8090e00f40094e3c7020,
                0x23beddf648ab736ba400010a1820011790354e2fc8a5442])))
            (.node
              (.leaf 5896 (packHex 0 [
                0x100000000000000a7cdeb8,
                0x19266095b36ed17043201b83c3010002934b0132e8b0c88a]))
              (.leaf 5897 0x7c15435af4524a988))))
        (.node
          (.node
            (.node
              (.leaf 5898 (packHex 0 [
                0x8000000000000b7d05ab5e6fabd337,
                0xf08f2362fc40a841250900c000000000000001e0344e4b5b,
                0x5d57c2ea56c0678016958a08002ab04ac265d02659b80003,
                0xe830400074f05e84f46b2f90c0840003aff9365b4784de26]))
              (.leaf 5899 0x1336d161de0418de62))
            (.node
              (.leaf 5900 (packHex 0 [
                0x6000000000000057ba44d5c17593b,
                0x27a5bde21a41bf8102208e0800d9554c7e6b5732bfb00013,
                0xdc402000a449c82978e5e708c08300474cdf5cb65b1ee79a]))
              (.leaf 5901 (packHex 0 [
                0x600000,
                0x354250bf6bf1a30ce305d030ac0aa805203c7080,
                0x377f2bbd67577475580000c61870002e318c7a5ac3e8426]))))
          (.node
            (.node
              (.leaf 5902 (packHex 0 [
                0x8000000000001390e16092f5,
                0x84b0e420f9e388d0a9208065838100037c48557f56ac720c]))
              (.leaf 5903 (packHex 0 [
                0x4000000000000000c733f6540ae52a736d2f604380118,
                0x2060200c36719774578f67cfc1020002c574247b401bb5a6])))
            (.node
              (.leaf 5904 (packHex 0 [
                0x472a2f43df8e0002e2d3002880078,
                0x805020004126d42464b78d674102000204adfa6d62caaa4a]))
              (.leaf 5905 0xab2b2766c34ac2e58)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5906 (packHex 0 [
                0x20e9db,
                0xf08abcbf8e11e0a00ec00235628300211cf3fb38a766d62a]))
              (.leaf 5907 (packHex 0 [
                0x180000000000,
                0x2e48fb2929c3d677bd71da043503900213da1c28000000,
                0x1cf2fc47e38b05f64378680e10033e7182001b78,
                0x773f405f8df9b000288081001233e32235e338b4a980001,
                0xf83080027077affca2d0704140860002469028f533624d36])))
            (.node
              (.leaf 5908 0x1fe2520786b954c102)
              (.leaf 5909 0x20008004351d85e5e554a)))
          (.node
            (.node
              (.leaf 5910 (packHex 0 [
                0x80000000000068,
                0x4509e133e5266e51ac833f630842004364c100fd3bb6462c,
                0x427d3a4651806900172a0c08006b446d5fcfb664f5680003,
                0xf8304000e750a72d54a1bfec00840003229eb3273e90fdbe]))
              (.leaf 5911 (packHex 0 [
                0x10000000000000001b97d9,
                0x52e82a74272fc8101b600634c3010002351cd8eea20bb73e])))
            (.node
              (.leaf 5912 (packHex 0 [
                0xc00000000000000560d57964c0,
                0x35d0c48b67c0b10036fc8c08003dc51372dcd42ec6900007,
                0x144040002e1dc1faa88b3d718083000410fffe41aabe8104]))
              (.leaf 5913 (packHex 0 [
                0x8000000000005e6fb5709b3c,
                0x9dbe796024548c01038105f184010002c10b9d1f570c419a])))))
        (.node
          (.node
            (.node
              (.leaf 5914 0x3cde75bc8bfe1934a)
              (.leaf 5915 (packHex 0 [
                0xc00000000000150,
                0x9f991ef94450635073fbce27431082916a8e140000000000,
                0x2a213823bb0c89cb48d80bc0b100372b8c10145b3f07d,
                0x5c540f958100280004a10a0c013802dee814d69b7ed80003,
                0x1830600517f6225ca9af10098106000dd9695ad830225fe2])))
            (.node
              (.leaf 5916 (packHex 0 [
                0x218285,
                0x8760746b7dea65000fa00272c28300179ac8213ec4d28b1e]))
              (.leaf 5917 (packHex 0 [
                0x4d444d3bbb6f54bd003b8035c00bf,
                0xe8602007316a6605aff9fdb1c10200047d1d33c0d367eae2]))))
          (.node
            (.node
              (.leaf 5918 (packHex 0 [
                0xc000000000004f3,
                0x13d8d8b289ff5a2f763f4e30441884295b90140000000000,
                0x1527e8a64b1b6aae5b89e1c0e180527e0c100f750cec5,
                0x3cdf4e1ffa00308006630a0c001ed7da50921e6f2e280003,
                0xf4306002ea14331b236744ee4106000389e5c685b1810a30]))
              (.leaf 5919 0x2e214e2ae762aa256))
            (.node
              (.leaf 5920 (packHex 0 [
                0x40,
                0x12745d5ed70c465d9640005362030002877992805c88a2c8]))
              (.leaf 5921 0x4e8aa18efc5b29c3e))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5922 (packHex 0 [
                0x600000000002b7cfc7,
                0xc6dbb689e580dc69e4123a386052421880a0000000000000,
                0x6125c7481ced779956dcc616416300af4b0e10afaa2147f,
                0xd2226c04b30045800bac0a0c003209a99e29696154480006,
                0x38306000da775670c2789106c10600027419081e8fecdd6e]))
              (.leaf 5923 0x13ca5652dfec3fbcba))
            (.node
              (.leaf 5924 0x10002ef5ade058a484fb2)
              (.leaf 5925 (packHex 0 [
                0x2400000000000002e469683d4f3,
                0x4218f259ec1048068c10c180141eeb436a3734fc888000a,
                0xe040c001f61e97df9df9d328c08b001263f5c8b67d412c4c]))))
          (.node
            (.node
              (.leaf 5926 0x2da9995088212574a)
              (.leaf 5927 (packHex 0 [
                0x140000,
                0x6c5e80b95ac8681491456cf3fc6d09b60b0e392020,
                0x1982df8024b41da67dfc35817c007c1e181,
                0x80526b6059544299b8dc0002b888080004ba88d399976bdb,
                0x582040004f5303cbda4309fa408500027efbbbff77d8b4fa])))
            (.node
              (.leaf 5928 (packHex 0 [
                0x24000000000007ef0dfb2e51,
                0xdf2536fe08094570718068c8f20400000000000002dc8e4,
                0xa088704fc8f0007f5855052e027194387000000000000000,
                0x3e67bd9d4e0fe5ad71e9f01e40074b630609d81db1a0fb74,
                0xecea9a00b00015c6285000400a19f870b23811e000207102,
                0x800ec37652b067b06c210000308614008b649d8cac2c830e,
                0x2020a001443e874e20c38a6140890004248a57ca322695b8]))
              (.leaf 5929 0))))
        (.node
          (.node
            (.node
              (.leaf 5930 (packHex 0 [
                0x100000000000000,
                0x6511cdaaba2010925c54eaa15414b809c6b8e1819d40fc4a,
                0x9f28fb4635802c0005718a14006f07b36ab0f6cb8c880001,
                0x8430a00389c8a805b34a797d4089000a07204a41d9a2a406]))
              (.leaf 5931 (packHex 0 [
                0xa000000000008ae1690fca412e00d1,
                0xb63191e3684db8587bf901000000000000000f21d90412cf,
                0x1755b4bf7640be803e148c0c0282d33c192bea457b500015,
                0xc440600114f3ffe0a037775a81050004532f73f73bc7b022])))
            (.node
              (.leaf 5932 0x2c14725a044376e7a)
              (.leaf 5933 (packHex 0 [
                0xc0,
                0xaf500b76d1e6d6efa800057020b00042d7209e242736dea]))))
          (.node
            (.node
              (.leaf 5934 (packHex 0 [
                0x200000,
                0x9b32ae8fed833b975e6afd3312015c810df3c7020,
                0x96f92fde248b27050000168182000268664989fd454fb6]))
              (.leaf 5935 0x2d316e9595b097d1a))
            (.node
              (.leaf 5936 (packHex 0 [
                0x60000000000345c090,
                0x965c19394cfba61622323a3870526b9080a0000000000000,
                0x5f36078a18a7015d0110b2616416300af918e1106f18f1d4,
                0x7ab85d88c90045800baf8a0c0000d88912adb454b1000006,
                0x3830600149179fd61bde710f8106000297aca5299f04f500]))
              (.leaf 5937 0x13ad7c14b36f9e8662)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5938 (packHex 0 [
                0x200000,
                0x619a269747241c8764e0fa30c80d100732d47020,
                0x28fb611b66c184b240000ea1820005aa756a992d1b143a]))
              (.leaf 5939 (packHex 0 [
                0x80000000000483073813c226,
                0x24b1d3a21ac690518fe21a8be401002694232497e2e62014])))
            (.node
              (.leaf 5940 (packHex 0 [
                0xc000000000005ec,
                0x66df06cfbcce278bd797230441a842ca810140000000000,
                0x14443d14b5bd6cf7ccbbd7c0e20052b20c106f575c317,
                0xa8f6776ee200308006660a0c0040c8101ba8b39276200003,
                0xf4306007b2d7fb2a2736d97941060003a789a51416fc8c70]))
              (.leaf 5941 0x20008cacdc49108cf6158)))
          (.node
            (.node
              (.leaf 5942 (packHex 0 [
                0x100000000000000032bb73,
                0x20abdbb24b02aa7028200bb96301000623b4fcfa5c2b7df8]))
              (.leaf 5943 (packHex 0 [
                0xc00000000000176,
                0xc00968fc826fc1847d975e2743128294028e140000000000,
                0x84f606a151ea03b59e0f2c0b18037580c1006c8eeed8,
                0x3b6f328f3380280004a40a0c008c564420b9b577e1800003,
                0x1c30600089aa67cace10ec1e0106000332b405e081478fca])))
            (.node
              (.leaf 5944 (packHex 0 [
                0x56d36459647fed3583a6c038400cf,
                0x48602006b7547ba3043635324102000577a6e84d0149c162]))
              (.leaf 5945 (packHex 0 [
                0x4000000000000002a2cced9be8db8ce889af60640021b,
                0x5460200190774a711c679f4e01020003a4ff6f775da2700c])))))
        (.node
          (.node
            (.node
              (.leaf 5946 (packHex 0 [
                0x8000000000000259037ba634,
                0x9152e704adf486c0754045c503810004352283700153ca0a]))
              (.leaf 5947 (packHex 0 [
                0x8000000000058a4d744afd0330e4cd,
                0xf1c1f9643c694892b93100c000000000000004248fa7ff0d,
                0x26fa7edbf2c0958029818c080147b4a59f0d59ca42280005,
                0xdc3040036c93e96121226fb8408400095a68a9637c2584c0])))
            (.node
              (.leaf 5948 (packHex 0 [
                0x234acb,
                0xc0fbd91f2a4ce52013e0039e628200024e5fd0a034ddc5c2]))
              (.leaf 5949 0x100030cb9c844fa88deea)))
          (.node
            (.node
              (.leaf 5950 (packHex 0 [
                0x10343d,
                0xa659830fbee975000ae0015662810002dbfb0bcc2fcc863a]))
              (.leaf 5951 (packHex 0 [
                0x180000000000,
                0x1bf4f7a6bda7dd30987886643583930217271c28000000,
                0x1ae28180bf225687553d380e20034281820015eb,
                0xcb629f4c9690e900028a880c0005af55a927a28365180001,
                0xf83060008aa01586f99a765b8086000247496aee8f8c786e])))
            (.node
              (.leaf 5952 (packHex 0 [
                0x400000,
                0x96de7d427bf5f5d8f196310ac0a90050bd07040,
                0x21c0f66267568d497c0000c418400028fea1dda9a99483a]))
              (.leaf 5953 0x324e9c725650c5948))))))

/-- Kernel-checked Algorithm 1 certificate for `5890 ≤ b ≤ 5953`. -/
theorem certChunk_092_ok : ∃ node : CertNode, verifyNode node 5890 5953 = true :=
  ⟨certChunk_092, by decide⟩

private def certChunk_093 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5954 (packHex 0 [
                0x80000000000000002c3f82ae6c980d008a2c2035000bb,
                0x485060023df6306a50a7499281050002184055a164aab43c]))
              (.leaf 5955 (packHex 0 [
                0x30000000000041d481751317d67905eb8,
                0xca2319e242427355c80431d721f6a7008cfb7db0019c0038,
                0xf450200012a7465ec41f0e93c1030004bacf7baa130a9cb2])))
            (.node
              (.leaf 5956 (packHex 0 [
                0x2000000000000002b7bce2,
                0x6c1ead6116e72df036a0138b230200023dffa5c6fa457ad6]))
              (.leaf 5957 (packHex 0 [
                0x600000,
                0x722edeff5701a5da1a3cffb0ae0ab4052a9c7080,
                0x198a8d2bf586604972c0000c6187001123eb25eaf0b79cc0]))))
          (.node
            (.node
              (.leaf 5958 (packHex 0 [
                0x200000,
                0x6dd95be81400669c6e5c174311c155c1052387020,
                0x1027839df5b77d03a0000162182000633cf605bdabf771e]))
              (.leaf 5959 0x3150d4cee1c802664))
            (.node
              (.leaf 5960 (packHex 0 [
                0x1000000000001560d2732958c822653,
                0x3f0b2623c85a187139d9018000000000000002744ad1e1b9,
                0xe891e292f5c08500222c0c100068445b6591e9438ed00005,
                0x283080004aeda74ee18506b8c0880002da9935d6be8eb51c]))
              (.leaf 5961 0x36b3072d34c5b095a))))
        (.node
          (.node
            (.node
              (.leaf 5962 (packHex 0 [
                0x20,
                0x130a348cb8224d043c4000eb820100026aed983a5ef97054]))
              (.leaf 5963 (packHex 0 [
                0x60000000000001f9605e1f6b2a27f,
                0x49b925e21b41da811c308e0800a6378c78fce6cdab600015,
                0x28402000d239038909fa7a0e4083001b4eead7056566fd4c])))
            (.node
              (.leaf 5964 (packHex 0 [
                0x400000,
                0x14c19500dcb890139801019a5f1cc29fc3258a48040,
                0x58232ca03f09fe7d2400026e18400063f7396abefa2b0dc]))
              (.leaf 5965 0x20002c3d4a22953c6fc1a)))
          (.node
            (.node
              (.leaf 5966 0x2cd59001c977c40d4)
              (.leaf 5967 (packHex 0 [
                0x3000000000007cd7b159f31ce21a8d196,
                0x13031fa2fe03ea2f88041b7b8b62fe5ba9b4f27c01f4004d,
                0xd45020019dd11b230a71cc028103000cdf17a2b3c9fbf524])))
            (.node
              (.leaf 5968 (packHex 0 [
                0x40000000000000040b07c1b5b0a07c700569205480197,
                0xac60200077bed64961b8ecdec10200138d20ec90148d3c74]))
              (.leaf 5969 0x7cacae2748ea302f8)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 5970 (packHex 0 [
                0x4000000000000007af52a2b60455218b7ed7607140297,
                0xd860200110bae923349085018102000215804038a0d64a60]))
              (.leaf 5971 0x21e8c280ccb6570618))
            (.node
              (.leaf 5972 (packHex 0 [
                0x100000000000be47861bb016a,
                0x72efe78b94ba8d0123c13e6c840200039be8fcff6a463da8]))
              (.leaf 5973 (packHex 0 [
                0xc0000000000000058d7d6448b94574af085da063c0218,
                0xcc608004247027af0675bb1ec10700038b7cc6438f200332]))))
          (.node
            (.node
              (.leaf 5974 (packHex 0 [
                0x600000000001c10334,
                0xca3217c0fc31c98c0f2683edc629c1c80a0000000000000,
                0x8a24436292378d757d931de17c18480cbd58e1184c62929a,
                0x574473f589804b000d2a8a0c0003762ac0e0c0df8d280006,
                0xcc4060025fee4d8e37dbb66d4106000a9f650a401963aa5a]))
              (.leaf 5975 (packHex 0 [
                0x1258ca,
                0x66b826588d03ba2012000311828100034e48a3b16450ceaa])))
            (.node
              (.leaf 5976 (packHex 0 [
                0x200000,
                0x726f0eb47d0d42c513b9b6a911c15441034347020,
                0x786678e564f1e7bb4000160182000237f349ca8e8d3a16]))
              (.leaf 5977 0x28c3c9809e2d8e4ee))))
        (.node
          (.node
            (.node
              (.leaf 5978 (packHex 0 [
                0x20,
                0x503121b9407d377634000380201000628384b4ffca72112]))
              (.leaf 5979 (packHex 0 [
                0x20,
                0xc5aec03bda290574c00036620100036659083da741fc0a])))
            (.node
              (.leaf 5980 (packHex 0 [
                0x10000000000000f,
                0x2b223093e5148647fd641ba21c27e01d1cb8e19980976f27,
                0x2d13c0f60b8048000c560a14006b73a6fad0b7229a500002,
                0x9c30a004d231449867ac62b000890003d2f2720624c6632a]))
              (.leaf 5981 0x2000b9975692eeb87c352)))
          (.node
            (.node
              (.leaf 5982 (packHex 0 [
                0x8000000000003108d41f03fa,
                0xe64fd1bf0aa689c0c280a20463810002f613b2c2889a69fe]))
              (.leaf 5983 (packHex 0 [
                0x20,
                0x3430b01f8ee6a2d598000732201001063f054f8f19839a0])))
            (.node
              (.leaf 5984 (packHex 0 [
                0x906a8c0134ebfaa52464403c400e8,
                0xf860600161a4388726f72deb81050003fa8881758814539c]))
              (.leaf 5985 (packHex 0 [
                0x200000,
                0x25c165daccdaa5e33f6e0030b80ba005ed547020,
                0x7fbb398470a840400000d418200045f9c413d5e9bcf9e])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 5986 (packHex 0 [
                0x400,
                0x10ad307401d2075ec3338ce08e803cd646020,
                0x143f4754cf65261740000aa18200035dba624f074795f6]))
              (.leaf 5987 0x325741a01d6f3c922))
            (.node
              (.leaf 5988 (packHex 0 [
                0x1474ea,
                0x11aad2fa982cd9c00e000209c28100026368fd9092b7fd62]))
              (.leaf 5989 (packHex 0 [
                0x1011b8,
                0xc45323dafd4182009e00123828100037aaa17c21ff9ad66]))))
          (.node
            (.node
              (.leaf 5990 (packHex 0 [
                0x20,
                0x6ff34e55cd468c1409c0010f620100113dce78ecdfbe23f6]))
              (.leaf 5991 (packHex 0 [
                0x8000000000009d,
                0xde133fc9ada2dc9115d8232304416042575100fba8fe3852,
                0x38715e9ea300688016e10a0800563a5787debf4eb2680003,
                0xf0304000b924033a5b9db0dc008400595a03b7e8bef776aa])))
            (.node
              (.leaf 5992 (packHex 0 [
                0x20,
                0x41a9ab44f4b6b8ef100007e820100054b35cf33b25a057e]))
              (.leaf 5993 0x10004a168e30c95b7d7a6))))
        (.node
          (.node
            (.node
              (.leaf 5994 (packHex 0 [
                0x4000000000000000a08072458a4baf0dfe3fe04100108,
                0x3c602000a9e6c3499a1c38a1c10200035e41d671a9ddb654]))
              (.leaf 5995 (packHex 0 [
                0x4000000000000002e938e6f8e54232b7d1cca07d0030d,
                0xcc6020008c04e0e6be2b03e0c10200024c88c9c56cae953c])))
            (.node
              (.leaf 5996 0x116fe4d50ac0d14738)
              (.leaf 5997 (packHex 0 [
                0x4000000000000003556078de1de80a6ef434a05fc01f6,
                0x8c602000c2fe26b55c905e6f4102001622a8cb98ba5cd1fa]))))
          (.node
            (.node
              (.leaf 5998 0x271f99e42ea6cc54e)
              (.leaf 5999 (packHex 0 [
                0x10000000000000002b9cbb,
                0xa11b54434477709021e008d5030100029a925d1f844dbf98])))
            (.node
              (.leaf 6000 (packHex 0 [
                0x200000,
                0x389d50526906236cb5d99a90c20c9006bf447020,
                0x2aba59d37ec24f258c0000e218200036178f2b1296c58be]))
              (.leaf 6001 (packHex 0 [
                0x19b9d2,
                0xb772bb98856b2e01960056f62810002c85972393cda1fe6]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6002 (packHex 0 [
                0x40,
                0x4234fb6d20a0f10ddc00070220300085b8d4e80e952fe1e]))
              (.leaf 6003 (packHex 0 [
                0x40000000000000050a826f655b9eff778b14e07080290,
                0x206020006479be1f140eb99241020002192575049dfb4c46])))
            (.node
              (.leaf 6004 0x2e543daa8252a8490)
              (.leaf 6005 (packHex 0 [
                0x140000000002,
                0x28f94a159ceb3dc6bf289f0c449a0fb918acb72020000000,
                0x52cca78760885760baf2dc822f00ebd318180bf41,
                0x957f86b3ac826100046688080088776fbd89125dbdf80001,
                0x503040019c6dd0be148be7118085001dbe3963001ad605de]))))
          (.node
            (.node
              (.leaf 6006 (packHex 0 [
                0x20000000000012a1833d433,
                0xe689fced537d05c5e07ed07e07020380000000000005b368,
                0x3ca0e7f112d109d46285305080253e23869161184760a339,
                0xe1766e019800580a28500f7b180b275e8b55bda000681102,
                0x14a6349f206680a10300007b0610003e0508bea51da971,
                0xd82080003500eb5dc40afc9180880003235dc2c0b53b3228]))
              (.leaf 6007 0xaedebcc40fe4e7fdc))
            (.node
              (.leaf 6008 (packHex 0 [
                0x200000,
                0xfcd294a281378bd3617f067d196231c255fc88020,
                0x9f060f08cb32c97d400021618200048badcfe7ee72a634]))
              (.leaf 6009 0x2531d639bc6170ca6))))
        (.node
          (.node
            (.node
              (.leaf 6010 (packHex 0 [
                0x100000000000000a942dc9068,
                0x7d2e5f6065b085a05aa02d5c8382000283f47c679cb9d95e]))
              (.leaf 6011 0x28ea8b24aa07ecc1a))
            (.node
              (.leaf 6012 (packHex 0 [
                0x800000000001aee9d08b023030a4a9,
                0x6ab1f2633c48184e190100c00000000000000100b7cd60b2,
                0xa189088ca440708019da8c08003e4f0bebf7a5e05e700004,
                0x4430400001cc0d16b7f496c1808400032a9d85fc0e217032]))
              (.leaf 6013 (packHex 0 [
                0x20,
                0x48dbc582d820203a900003fa20100035d32ae999bfb14ae]))))
          (.node
            (.node
              (.leaf 6014 (packHex 0 [
                0x600000000001b9b3b5,
                0x7fc9d82b4d52170d74f21032ac44dc6480a0000000000000,
                0x44ecd5b3db9f2da6ca750d614c1448097178e1050e8556aa,
                0x28894dddb58041000a5c0a0c00798550df052c9833680005,
                0xac30600212e58d699a66e0d68106000299ef121c7a49c19a]))
              (.leaf 6015 (packHex 0 [
                0x20,
                0xaf151cf848b796a41c00081220100026514df2dea93a3c2])))
            (.node
              (.leaf 6016 (packHex 0 [
                0x3000000000001c61d6d91cde0765d21b8,
                0x8dcb1741f301eaca88040a0932b6bfca18afd36401780030,
                0x54502001f56d6fcc69721b15410300042a8cb1c8fc34cea0]))
              (.leaf 6017 0x3992eb3bbdb437d9e))))))

/-- Kernel-checked Algorithm 1 certificate for `5954 ≤ b ≤ 6017`. -/
theorem certChunk_093_ok : ∃ node : CertNode, verifyNode node 5954 6017 = true :=
  ⟨certChunk_093, by decide⟩

private def certChunk_094 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6018 (packHex 0 [
                0x465726537014649acba34024c0065,
                0xd4502000f9580eb23797aafd41020004ff29dd5ace2a4446]))
              (.leaf 6019 0x27fdfe4c7ab104826))
            (.node
              (.leaf 6020 (packHex 0 [
                0x4000000000000000401d704b75b586f35978e02ec0098,
                0x20502000db51730aa9f29201c102000d99660ed708c26b4e]))
              (.leaf 6021 (packHex 0 [
                0x1000000000000000b2e00d,
                0x34336998736e77f03320117963010006f9362ddd30fd513a]))))
          (.node
            (.node
              (.leaf 6022 0x2cd057e212fd219d2)
              (.leaf 6023 (packHex 0 [
                0x200000,
                0x13b41ca60337fc16acb824f0da0ed408e1a07020,
                0xd92db067705a870d40001041820002513270e2850b6598])))
            (.node
              (.leaf 6024 (packHex 0 [
                0x20,
                0xb1049ac0576f5ca580003a820100021d5780adfe314230]))
              (.leaf 6025 (packHex 0 [
                0x2000000000000001a8e177,
                0x6683ac9dcab82e502fa00f9443020004f5e42baa0a858acc])))))
        (.node
          (.node
            (.node
              (.leaf 6026 (packHex 0 [
                0x80000000000017,
                0x16dd4773d9e2e86b4254c6e2642f8826fd40e0d4a91ca0c0,
                0x9ccb2330410052000f5a8a0800460141e1f4a1aaddc80003,
                0x4304000b409b5d12195005e8084001ca5f910912b68c1b8]))
              (.leaf 6027 (packHex 0 [
                0x42569aa41a01079a568340264006d,
                0x45020008666b56b5b15ccd7c10200022290f73fa1d9b4f6])))
            (.node
              (.leaf 6028 (packHex 0 [
                0x218a1e,
                0x871e54a37881cfe01040029e4283000264dfd72e25b7983e]))
              (.leaf 6029 0x10002d959e120f6fa3cfe)))
          (.node
            (.node
              (.leaf 6030 (packHex 0 [
                0x3000000000010f1f8ecf2806bace4e551,
                0xd9b323a38a052d9cc8044604a33a703cc8716ec40230005d,
                0xbc502001071358ec5e647298c10300066ddb43c33669f0de]))
              (.leaf 6031 0x57aae7fd4604a8a80))
            (.node
              (.leaf 6032 (packHex 0 [
                0x10000000000077e240a2cfd9329dd4d37c98aa4b079,
                0xa8bab8a101c000000000000e0d6ea6b020171e51166daec3,
                0xe84730302b11c3000000000000000e32698ac5672f1cec5d,
                0x7d814d00636818287a2834ac19d8c2b955d0061000cd2142,
                0x11125054e1c39aa6350000d3881000bffc6c6a0787f309,
                0xd82080015dd3c95fcc7b3e86c0880007920e582ba902178a]))
              (.leaf 6033 0x13eb11dcf949e2a8ea)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6034 (packHex 0 [
                0x10000000000000006cb25b,
                0xc6e48e27a04c6e302b200d2a4301001212afcef0e2b32082]))
              (.leaf 6035 (packHex 0 [
                0x400000000000000044173423ca1b74cf94e3e03c000e6,
                0xb4602000c8e24b3524482dcf41020005de56e7999b300d1a])))
            (.node
              (.leaf 6036 (packHex 0 [
                0x40000000000000049556067bd742842764c4a05bc01d2,
                0xec60200050ac9ec73805960081020002d3dcfb2bbb9c91b2]))
              (.leaf 6037 0x10006ed51f31afd9dad20)))
          (.node
            (.node
              (.leaf 6038 (packHex 0 [
                0x800000000000151d6ea1e4ab,
                0x4e4ea54117c188609de07280838100029211cf4be7bb893c]))
              (.leaf 6039 (packHex 0 [
                0x200000,
                0x382bee73541f0a8172eddc7cd1a625242909048020,
                0xaf64206296b13241c000230182000402829011897578ba])))
            (.node
              (.leaf 6040 (packHex 0 [
                0x20,
                0x8e10b69d3205dcb1800050c2010016a67c1ebfe1f09d7e]))
              (.leaf 6041 0x3aa8bdb0228115682))))
        (.node
          (.node
            (.node
              (.leaf 6042 (packHex 0 [
                0x8000000000000c,
                0x676ccab3f554498ba22326a20c26581b4320e0c36669d03c,
                0x87b971876f0046000bbd0a0800945519866740a2a4e80002,
                0x843040014aea996f06dfb8bb40840002dac6acfaad201c86]))
              (.leaf 6043 0x3b9487a7bb98d5c1a))
            (.node
              (.leaf 6044 0x10006afea0f4fef887bfa)
              (.leaf 6045 (packHex 0 [
                0x1c000000000007beffefe144ff49a753d431cc5,
                0x306aa05e742203000000000000006bf12d3ca9c1982f20f0,
                0x3181d700b10a1829045621f4379e2eea68d00820014bd142,
                0xa90f25079d4f220c50001368810004b171837f44e34d6,
                0x38208001bb5bb3123be91fc6008700035f8f351a3e700752]))))
          (.node
            (.node
              (.leaf 6046 0x28af887a23cd94e300)
              (.leaf 6047 (packHex 0 [
                0x1170c8,
                0xfcb1f2f04c5584c0116002e4c28101094e5aa90190a83526])))
            (.node
              (.leaf 6048 (packHex 0 [
                0x800,
                0x2d9b8d4c20c75321f596382081c033f746040,
                0xf7789d1efaaa04e5400009c1840002689acdfb3b65ff04]))
              (.leaf 6049 0x2b7e7611bf1916816))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6050 (packHex 0 [
                0x80000000000000,
                0x6daa2801099f4eb6fb3c22a1c41ee8130a98e0cf827e2bfc,
                0x8c53d3790a803b8008f78a080033a685905d83c337b00002,
                0x1c3040002677f51cbe2fc17f80840004181a919d568053ca]))
              (.leaf 6051 (packHex 0 [
                0x200000,
                0xf16eb8f982e05bb1bfb14391f22034f04a0f7c8020,
                0x10356c0fbab2c74140002f0182000786e61c71a1d0f1e6])))
            (.node
              (.leaf 6052 (packHex 0 [
                0x20,
                0x1aca873eec94fb16d800033e1810002320b6bb9be76f9a0]))
              (.leaf 6053 (packHex 0 [
                0x6000000000000001c0f20c,
                0x36ff6bae7b6d5370218008a7630800048e7f7a572a6f265a]))))
          (.node
            (.node
              (.leaf 6054 (packHex 0 [
                0x20,
                0x1416aeddd930377ca80004442010013960818f535e37334]))
              (.leaf 6055 (packHex 0 [
                0x1000000000000000185cf4,
                0x97da3b60719b9e7019600572e2810004a7ca314586b3ab28])))
            (.node
              (.leaf 6056 (packHex 0 [
                0x2000000000000000c95eb1,
                0x209c807ac912345029a00c716302000e52370f91f0c420bc]))
              (.leaf 6057 0x3066c5d31e26e3206))))
        (.node
          (.node
            (.node
              (.leaf 6058 (packHex 0 [
                0xe00000000003fc0908a1adaf0ba1a7c675ae63e85e3079e,
                0x6210180000000000000b2e32cb56a4c3ff62cc1d0c2f02ff,
                0x18f0e1c2e53ecfd8df69c769901b00c30028d3142002276,
                0x15ecc74358f085000216881001029655508cac83d7a80001,
                0xb4306000503e5114d55540e8008700027e3d2e3e7c782e84]))
              (.leaf 6059 0x9099881e786b7c0ee))
            (.node
              (.leaf 6060 (packHex 0 [
                0xc0000000000000906b2193d88c37d,
                0x36e28bb61941a680ea3b8e100039a10292364c4b30780012,
                0x94408001ad4497cf7cab8c19c08700030e2aca0b8b9c7918]))
              (.leaf 6061 0x10002eead8e6620c257c6)))
          (.node
            (.node
              (.leaf 6062 (packHex 0 [
                0x20,
                0x123b4e600b2cd322200007c82010002b10b0d1ad6abbff4]))
              (.leaf 6063 (packHex 0 [
                0xc00000000000000a1791b92f2b,
                0xd930b98fabc0eb0058498c08008f81c604182270a8200009,
                0xb0404000765bf81660524ff3c0830004a95a5730a92a4a2c])))
            (.node
              (.leaf 6064 0x2bc54685e46740b2c)
              (.leaf 6065 0x10056888b9e699c28b552)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6066 (packHex 0 [
                0x60000000000003e3171282e651267,
                0xa977270e20425501a0c18e080137685619c766334a58001b,
                0x484040033d4f20605e0121df40830002c9f498245e35ad9e]))
              (.leaf 6067 0x13c6f7ff5f6003e7c6))
            (.node
              (.leaf 6068 (packHex 0 [
                0x80000000000002,
                0x830ed8b14d348c6942ec07623c2af820f9a0e0ce101360ba,
                0x7c9cbc531e804c000d898a08002e36afb86bbd0750300002,
                0xc430400067f3e3dca9c4dcff80840004a71884ab11097326]))
              (.leaf 6069 (packHex 0 [
                0x3000000000000001d839d9,
                0x2aa7108298ca8ff030400fe02303000559cf29a7d59f19da]))))
          (.node
            (.node
              (.leaf 6070 0x4cff0558e0235f4be)
              (.leaf 6071 (packHex 0 [
                0xc000000000003bc,
                0xc66f8d6374ad26e5d489c62ac372831f8990140000000000,
                0xb31ef49f9b57a22b6accc40c38040e58c100a73ac8bb,
                0xaba88426f1802b0005448a0c00aa465c153721d7c3180003,
                0x68306001765cc967ff1ae230c106002d6c04e97f1eca0182])))
            (.node
              (.leaf 6072 (packHex 0 [
                0xc00000000000298,
                0xaeb554b5702dadc2dec4b22dc3cb83aa7990140000000000,
                0x973d525f551f1007835afc0d3804a2a8c10148cba7d2,
                0xb98f53e06a802e0005dc8a0c001a1fbdca4564ba3a680003,
                0xb430600108703d8e3bf247e6c1060002b338a02457661f62]))
              (.leaf 6073 0x2ca56c1c4bce043a2))))
        (.node
          (.node
            (.node
              (.leaf 6074 0x100054aea1bd277775eee)
              (.leaf 6075 (packHex 0 [
                0x80000000000073ef4bf99bafccd765,
                0xc322fbe3a855c868516900c0000000000000013741043edd,
                0x518efc4915408000201c0c08002ad628d1604e273ee00004,
                0xf0304000d2559c313b77423ec0840008708c7a7d6e037250])))
            (.node
              (.leaf 6076 (packHex 0 [
                0x6000000000021a707b763de52cef7975f,
                0x9acb20631684205d8808254c1c2ec78bf6331bf401fc0050,
                0x8850600106f2049bba708bae01060002660a484695bfb28a]))
              (.leaf 6077 0x200027c580201f207d344)))
          (.node
            (.node
              (.leaf 6078 (packHex 0 [
                0xa0000000000000,
                0xb57b5899df3f098430faa6e1941a800eb9e8e13732e43cd4,
                0x95d67c3bbd8050800ec68a0c006ca90b92b14992a8880007,
                0x6840600059a6b462a6abf3e4410500025b9d104b3f2bb43e]))
              (.leaf 6079 0xa0fa3c0e2c901d12c))
            (.node
              (.leaf 6080 (packHex 0 [
                0x14000000000000779521fb5ef794430,
                0x297c1e221c27c01cf398e2000000000000000109e1439b39,
                0xde61151ba9c06f0019608c18007ee57e3cc9f3506e28000b,
                0x1c40c0001792259a4780e03c410b000800ea1dd8a109b93e]))
              (.leaf 6081 (packHex 0 [
                0xa000000000001994d33d9c55a08b23,
                0xb302b4629835002ec4b1010000000000000002c8fb049dd1,
                0x891d2b9e44c08c00253e8c0c01d9967dedee580000a0000e,
                0xd440600107c87f7f37f7e7574105000a6c928473c37aa99a])))))))

/-- Kernel-checked Algorithm 1 certificate for `6018 ≤ b ≤ 6081`. -/
theorem certChunk_094_ok : ∃ node : CertNode, verifyNode node 6018 6081 = true :=
  ⟨certChunk_094, by decide⟩

private def certChunk_095 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6082 (packHex 0 [
                0x140000,
                0x4f864323990a1f25101fdb1fa46f09f10b7df32020,
                0x5ab029febfeb03669c8498183007fea181,
                0x8062094a876d9e72787b0002c78808001ec3d6f6d47a3718,
                0xb8206000861e94faa9e093a2c08500041574aa7e0d071a2c]))
              (.leaf 6083 (packHex 0 [
                0x2400000000000bdb3571992a,
                0x5513497ddd556458873e06c74120400000000000000d9034,
                0x3a093e162185ffe985605460284b2387000000000000001,
                0x798c9dc39fb80ba4844ff01ea0077c2306051971196f3590,
                0x13b2fa00b200163e2850013acacac3215f62c48000211103,
                0xabc19d477e5e7ba5c800003106140017cd8bde2987062f,
                0x4820a00062eb727b3cc557c8408900022c092f46da72eb94])))
            (.node
              (.leaf 6084 0)
              (.leaf 6085 (packHex 0 [
                0x100000000000000,
                0xc5f43ad7922212b70949dee15815180a1338e180b1744935,
                0x9151b03d4e802c8005900a14069413ae68c880bb9fa80001,
                0x8830a0000ff4419beac6193b808900264d13d132f48252ee]))))
          (.node
            (.node
              (.leaf 6086 (packHex 0 [
                0xa0000000000215d473efbd237a285b,
                0xbc832763784f885bf9e901000000000000001e05e479dbee,
                0x8638f2ff8ec0c1803ffa0c0c048e158fbd844df5df000016,
                0x404040019f4e77d1c4f99554c10500026079ff8cab900fa8]))
              (.leaf 6087 (packHex 0 [
                0xa00000000000257865ee70d1d531b8,
                0x86c854e29835082ecc91010000000000000001d69a0b420b,
                0x7a7d449432408c0025430c0c0196593baaeae002aba8000e,
                0xd440600309e3238cbb6c7549c10500080607f007c6ea9926])))
            (.node
              (.leaf 6088 (packHex 0 [
                0x140000000000012dd03e36e4df27e5d,
                0xe80d3c621c27c81cfa18e20000000000000000c1274feb81,
                0x397beb9c9d406f0019648c1801155941538eb7acdb18000b,
                0x2040c001de385404cf9db9c2010b0002eaf11df92ce7a0f2]))
              (.leaf 6089 0x42d1e41a2b43ebdb8))))
        (.node
          (.node
            (.node
              (.leaf 6090 (packHex 0 [
                0xa0000000000000,
                0xc1f3bb4421e2f1083c12fe21941a800ebee0e119985f4b5d,
                0x8c8df741258050800eca8a0c003877643fc60779dee80007,
                0x6840600081645a929ed8536d410500023d9b13197523ce00]))
              (.leaf 6091 0x2dce3697f6c0a5d3a))
            (.node
              (.leaf 6092 (packHex 0 [
                0x600000000001e7643c815776a940484cb,
                0xa8392063178422aec80814c08a806b3eb34ec3bc02000050,
                0xa45060017ece5b7e3f9377b8c106000403b08b1fefe93bfe]))
              (.leaf 6093 (packHex 0 [
                0x300000000000d35857b5ff0e6f20de36c,
                0x2add1d42af43449ac80423831cdbfb656b7eb39c01d00044,
                0xec5020015a9ff2b5f44ecdb6c1030003c77faef7befcc436]))))
          (.node
            (.node
              (.leaf 6094 0x242468082bf69185c)
              (.leaf 6095 (packHex 0 [
                0x6000000000000ae3508cedd102314,
                0x52aa3e862602ee8262778e08053e5387acce5a5b94d80023,
                0x304020001228599b330fea2ec103000945f62ed2236d0fc6])))
            (.node
              (.leaf 6096 (packHex 0 [
                0xc00000000001091,
                0x10914e1684a367986460762dc3cd83ad9110140000000000,
                0x20dd2081cbab723c873ee0c0d4004a5c8c104cb2f4a4f,
                0xcbba078462802e0005df0a0c006209763f3196d457280003,
                0xb4306026023b8a71fa0961534106000ab49b16cf4c4dae9a]))
              (.leaf 6097 (packHex 0 [
                0xc000000000002a0,
                0x99f799e68964659f5c36e2ac37483226410140000000000,
                0x3b1d27b483f394ff504033c0c38041150c101245d3041,
                0x16d6271385002b0005470a0c0067f3a4fac01be32f300003,
                0x6c306001bdd5ad2153fb0a9fc106000579f6a4f295c142bc]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6098 (packHex 0 [
                0x20,
                0xaace33b633b9bbfa78000db82010002a59089364c0a5c52]))
              (.leaf 6099 (packHex 0 [
                0x4675a1d53f1b8f5a8f96402880078,
                0x585020012d0c2b3c2afd35ecc10200029e2da9888fc10464])))
            (.node
              (.leaf 6100 (packHex 0 [
                0x400000,
                0x1468f60972545655ded1748311e158c108f5c7040,
                0x673f5ca6e63efffebc000164184000ab721206ce3f58b80]))
              (.leaf 6101 0x1001cab9a2a5229f75d9c)))
          (.node
            (.node
              (.leaf 6102 (packHex 0 [
                0x200000,
                0x40d92fcaf6717e31f7cf5ef710212b40d16887020,
                0x3f8c12f29b6992169c00013c1820007e68c37d31095c1d2]))
              (.leaf 6103 (packHex 0 [
                0x20,
                0x1272d793230a5bc5bc0002d21810002292dfeac8ae57884])))
            (.node
              (.leaf 6104 (packHex 0 [
                0x4000000000000004d28e58e469aa4828ce80606e40279,
                0xd86020010e3b5b91df8926b84102000403351b7ddf1cfd0a]))
              (.leaf 6105 (packHex 0 [
                0x200000,
                0x855780b8c6a0a04716badaab14e1ad017d6b88020,
                0x78a4e4e5ad4bba2940001aa1820003fec6d9dac9d75d06])))))
        (.node
          (.node
            (.node
              (.leaf 6106 0x5149f49309b35ea10)
              (.leaf 6107 (packHex 0 [
                0x200000,
                0x54377e732e7cad8551e1572b12216141142247020,
                0x1476526b5f58b488000016a182000373618a23f9270cbe])))
            (.node
              (.leaf 6108 (packHex 0 [
                0xc0000000000000fbf4373821c2768,
                0xf498383e1941a800ebc70e1000d090d59d88c67492000012,
                0xa8408001d20c28fb7ac6879d8087000578d4f9cc4391bcea]))
              (.leaf 6109 0x20007e9d00b79e127b7dc)))
          (.node
            (.node
              (.leaf 6110 (packHex 0 [
                0xe0000000000294a47c45f88ed1a5c008a55823ec5eb07af,
                0x201018000000000000103567a9fd0edab40f0ed19c2f0302,
                0x191e81c2a8bd1716b10cc1044bfb00c400290e142001e78,
                0x32fbf5b226df130002188810011a4e2b7a9e448796f80001,
                0xb4306000105127c3f74b25be00870006e1bf10df4cdb37f8]))
              (.leaf 6111 (packHex 0 [
                0x20,
                0x8e9eef34d60a8be8b800030018100048a7bcbc9f8cdab9a])))
            (.node
              (.leaf 6112 (packHex 0 [
                0x20,
                0x1d74dd93353f6499e000065020100368dd488afffa12196]))
              (.leaf 6113 (packHex 0 [
                0x400000,
                0x4e474c10bd48314d09728ad111c1568105fe87040,
                0x25544189970b203688000162184000258aed2224f170396])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6114 0x627ce30491fb69b26)
              (.leaf 6115 0x3160111806ef1b2c2))
            (.node
              (.leaf 6116 (packHex 0 [
                0x1fb3f6,
                0x7bafac57154102e011c002ff02810003af7b15029cfe5c36]))
              (.leaf 6117 (packHex 0 [
                0x180000000000b53bfb8a5a931,
                0x3505a787f80590f1a5024acac4030002efacb0cfc1be9490]))))
          (.node
            (.node
              (.leaf 6118 (packHex 0 [
                0x200000,
                0x7e7d8820125eca646cba78b714419a41623987020,
                0x80550b9676f58a90c00019a1820004e55aebfc88919962]))
              (.leaf 6119 0x52cbe1689840bade8))
            (.node
              (.leaf 6120 (packHex 0 [
                0xc00000000000000a7da9939495,
                0x8ec94cad3a41050068f60c0800576b12af6b473f5f18000a,
                0xe04040009e54104a5ad468988083000235244557be34d238]))
              (.leaf 6121 0x8ab222534a6e10142))))
        (.node
          (.node
            (.node
              (.leaf 6122 0x10007217b7bfda20cfadc)
              (.leaf 6123 (packHex 0 [
                0x1c000000000005320ebb0276ef40b2ed248a2c5,
                0x386b705fac220300000000000000459eacbe5bb745319aac,
                0x7681da00b2f1182942deb3997f5ee7ff44c00820014eb142,
                0x10d555f32706e3214900013888100045241740ee321e7d,
                0x282080005dc10d40525ee18140870003769c0bce94dbf2e6])))
            (.node
              (.leaf 6124 0x8177f8160bc0125d4)
              (.leaf 6125 0x20003de664dd0acb1cc2a)))
          (.node
            (.node
              (.leaf 6126 0x3d2872d7644cc3c4e)
              (.leaf 6127 0x283fc32dca114969c))
            (.node
              (.leaf 6128 (packHex 0 [
                0x200000,
                0x46fe7b789d4cabcbc0e5049b0dc0ee808f7447020,
                0x26b6f11a4c29651b30000106182002a7a5afb976b07652a]))
              (.leaf 6129 0x45d049a8bf2381e5e)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6130 0x100038579918060d827a6)
              (.leaf 6131 0x209f3ec8f452875c8))
            (.node
              (.leaf 6132 (packHex 0 [
                0x4000000000000003730c5aae4a8e41eafeb7605c801d9,
                0x18602000fcf812d9547f7b7901020003b603a3756c2add26]))
              (.leaf 6133 0x400052906a229238d767a)))
          (.node
            (.node
              (.leaf 6134 0x641ce0a7d8f4d70a4)
              (.leaf 6135 (packHex 0 [
                0x80000000000000,
                0x32cc58041fb4d6b3b27e536144138008d730e0c0f5f1570c,
                0xfefd4a8c1d802a00050a8a080063acd4e0a5cf1c43c80001,
                0x6c304002127ae0e614a4497180840004e3791ca072a88386])))
            (.node
              (.leaf 6136 (packHex 0 [
                0x100000000000373e48dc9c9feee0a2e13e195a4bc7b,
                0x20be7b7901c0000000000009f0e2328350f74167483796c3,
                0xf047f030ffb1c30000000000000014ec9e7368a2c8603b31,
                0xb181500064d518285326232e601201334f50062000cf8142,
                0x19c5e83c24125fb1fe0000d58610006dcec02f0f22d9e0,
                0xe020800041c6ced2012dba53408800045196836a41be2f5e]))
              (.leaf 6137 (packHex 0 [
                0x10000000000000018f1016,
                0x170b5934f0a6bb03120106463010009a905385b2220eb54])))))
        (.node
          (.node
            (.node
              (.leaf 6138 (packHex 0 [
                0x600000000000032e3a2780dd5c951,
                0xc3e0a1be2442be8222c78e080762d57826965d0719100020,
                0xb0402000bb4b7af689198c0a410300029e1734fa89cc2a84]))
              (.leaf 6139 0x3735969dde184d332))
            (.node
              (.leaf 6140 (packHex 0 [
                0x40,
                0x69b2568cd2564291f8c0011f02030012ad6efe8ce3c7d6d0]))
              (.leaf 6141 0x200070320de82755b33f2)))
          (.node
            (.node
              (.leaf 6142 0x8bd3dbc9e58c71fa0)
              (.leaf 6143 0xe97082028d3f11ae0))
            (.node
              (.leaf 6144 (packHex 0 [
                0x20000000000000011125d7,
                0xa0a5eebb7334c7f028000ba463020002ae33a21985faf4e6]))
              (.leaf 6145 0x1000a3ae265dd5e0f116a))))))

/-- Kernel-checked Algorithm 1 certificate for `6082 ≤ b ≤ 6145`. -/
theorem certChunk_095_ok : ∃ node : CertNode, verifyNode node 6082 6145 = true :=
  ⟨certChunk_095, by decide⟩

private def certChunk_096 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6146 (packHex 0 [
                0x80000000000002,
                0x5e110674e471b3a3c2877ee1e021c8161620e0c527d660fc,
                0x8b38ba3153803f800a040a08002fb984e9f4c6eeb0580002,
                0x443040012f2c9f09487f1e22008400be97ab5692e30f06ea]))
              (.leaf 6147 (packHex 0 [
                0x400,
                0x10b1aca4daf79484b0ad6a6087003796c6020,
                0x10652c4c068c5f0b500000a218200025a91093bc7ce0392])))
            (.node
              (.leaf 6148 (packHex 0 [
                0x20,
                0x171839b446c35e37840004d82010002b2480554c3a7c8aa]))
              (.leaf 6149 (packHex 0 [
                0x30f4a1,
                0x49aefaf73989a5000f40025b628400195d847c5240fb9f1c]))))
          (.node
            (.node
              (.leaf 6150 (packHex 0 [
                0x200000,
                0x1b9e48c81f8beeb37ac8a810ab21633b0472e308020,
                0x1278bf3cc575c5f0e40002e21820003a34817310771c466]))
              (.leaf 6151 (packHex 0 [
                0x600000000000001e462d0e86ee442,
                0x683fac261401330089860e080027b23637934ce1e668000d,
                0x4404000fab8be6ec5f3d02ac083000523fef183fea9603e])))
            (.node
              (.leaf 6152 (packHex 0 [
                0x6000000000000080838fdd91339b9,
                0xda9028761ec22d01733a0e080223b1832229dcec5dd00019,
                0x3c40200182c39110edbfb3bec0830002bcf938288c9f42b2]))
              (.leaf 6153 (packHex 0 [
                0x60000000000003debe89a71a29035,
                0x38481e3a1c41f30135148e08028c93db265d54e36f880016,
                0x58404001fd7ceb0902a1460e8083000523700868884518f6])))))
        (.node
          (.node
            (.node
              (.leaf 6154 0x1002e786c2ba514a73a46)
              (.leaf 6155 (packHex 0 [
                0x20,
                0xa3c64feb1af784aa60000f382010002872b00380c8b476a])))
            (.node
              (.leaf 6156 (packHex 0 [
                0x2000000000000000128afa,
                0x6d03eb31a7168e101c600697a30200025bfac3af6c6925c2]))
              (.leaf 6157 (packHex 0 [
                0x600000,
                0x3aaa8ccaa59cced18415c0b0e40fcc09e0047080,
                0x5f6ed003589967bd040001121860005bfe9e2c4595edfca]))))
          (.node
            (.node
              (.leaf 6158 0x2a485c9d9785d2d0a)
              (.leaf 6159 (packHex 0 [
                0x1000000000000002c2b9c9,
                0xe82e7bc2de56afb049c0202c230100022909c53fa565640e])))
            (.node
              (.leaf 6160 (packHex 0 [
                0x800000000007f11e649f22ecb91119,
                0xf12c73645c6dd89d87c900c0000000000000024fb0f27400,
                0xeaa764a63bc09a002bb70c08000bc99d2955e9e073880006,
                0x10304000df77327bf914ee1d40840004022c59a2c7e978de]))
              (.leaf 6161 0x100095c0a7acc8b172b4e)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6162 (packHex 0 [
                0x2000000000000e92586e314530b035137a8b1c5,
                0xf8811081dac203800000000000038ca781c09948daea072e,
                0xc5854051c02635c3860000000000000001542012d05297f0,
                0x339023019e0059f228500ba900d16ecfeb6eeba00069d102,
                0x8030201680a9c8c1b5c300007c861400f2f92b73e50abf12,
                0xd820800397451a992c429533c08800037419236f78db460a]))
              (.leaf 6163 0x2d6620fbb41f79f3a))
            (.node
              (.leaf 6164 (packHex 0 [
                0x80000000000002dd186666f3,
                0x7619744d32d86b073004392c381000398e48ebc622a1836]))
              (.leaf 6165 (packHex 0 [
                0x300000000000002b4cd518,
                0x92ca98f62395e5b04aa020d84303000339be486ec49d1a42]))))
          (.node
            (.node
              (.leaf 6166 0x43b0c41967fad0f64)
              (.leaf 6167 (packHex 0 [
                0x200000,
                0x304aa9711bc2180cd51b1090c60cd807007c7020,
                0x12622272f8e7cf74e80000e618200041c344b10500e820e])))
            (.node
              (.leaf 6168 (packHex 0 [
                0x3000000000002b520e0be96bade87ff19,
                0x873319422e024f1988040d86abea5c8fa32f459401940036,
                0xa4502000f96b91d28815f9774103000206b3ee9b952b0bac]))
              (.leaf 6169 0x4ac1d021f09ea96ec))))
        (.node
          (.node
            (.node
              (.leaf 6170 (packHex 0 [
                0x40,
                0x84ab587d48e9e642c40008362030003caba3f8b84c2b932]))
              (.leaf 6171 (packHex 0 [
                0x600000000000001ccd9e3dacc1481,
                0x4f7451a18c19f80e3f38e0800d02117ebf295a782e80012,
                0x3c4020003c4a3b3c7c22d91ac08300045eba2bf8c67fc2de])))
            (.node
              (.leaf 6172 0x376b638c18881f852)
              (.leaf 6173 0x2000e8603adb8b5e4b9c6)))
          (.node
            (.node
              (.leaf 6174 (packHex 0 [
                0x80000000000a607c0d63b5cb,
                0x25bb082a52138f0163e1bb760401000396e799d4fe1e995e]))
              (.leaf 6175 (packHex 0 [
                0x100000000000000015371e,
                0x481013252d152ab023e009b90301001c8da25dcd59c47026])))
            (.node
              (.leaf 6176 (packHex 0 [
                0x40,
                0x123f33afdc43ddae0400035a203000354eb0fe0a4d4d52e]))
              (.leaf 6177 (packHex 0 [
                0x200000,
                0x4ee703abc1335ba376bf63ed71a0244c277e348020,
                0x72543e2b93807027000022418200026ffe7a9adcb74f20])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6178 (packHex 0 [
                0xc00000000000008de1777d2b47f78,
                0x2236ca06144137008cd80e100090f2a9047f4351bc78000d,
                0x384080029d0d441e3d79079e408700020d88e16bedb94c82]))
              (.leaf 6179 (packHex 0 [
                0x110560,
                0xbe340c956bc90cc00ee0023d02810004cc3866182fb15e36])))
            (.node
              (.leaf 6180 (packHex 0 [
                0x4000000000000005c31b9aa4a15ab8a933346076c02cd,
                0xdc602000c593ce24d09363980102000657dac3f34e193da0]))
              (.leaf 6181 (packHex 0 [
                0x80000000000006f8f67417fc,
                0xac8f47985ab587d08ec060c6a3810002139f47455aed0a42]))))
          (.node
            (.node
              (.leaf 6182 (packHex 0 [
                0x1028cf,
                0xb9f0c918b04ce1c00ae00155228100022e2315e700d1718c]))
              (.leaf 6183 (packHex 0 [
                0x100000000000000110d75f,
                0x7295d3bc9dba0b70358012d80301003894941772997338a8])))
            (.node
              (.leaf 6184 (packHex 0 [
                0x400000,
                0x17100f65a1997a9be47817fcb1641d3c1b8c588040,
                0x599c9c35373242900c0001ca1840054261cf8770f638b92]))
              (.leaf 6185 (packHex 0 [
                0x400000,
                0x204d2c42d2292cf1afb3f11a0321e34ac4975308040,
                0x2738ce825a848b499c0002ec184001d7480876c0433e848])))))
        (.node
          (.node
            (.node
              (.leaf 6186 0x50529dfa4b4961a9c)
              (.leaf 6187 0x369d999fbccc106ee))
            (.node
              (.leaf 6188 (packHex 0 [
                0x10000000000000f,
                0x621b644e9350fbe6387c78222828d81e4c00e1a26fb88511,
                0x5984d092708049000cb18a1400f1589dcbe6fe4dd7a80002,
                0xa830a002007f88dac09ed965c0880002c295198fed1220c0]))
              (.leaf 6189 0x10009827633927421e0bc)))
          (.node
            (.node
              (.leaf 6190 0x21a5ec48e617b7a0c)
              (.leaf 6191 (packHex 0 [
                0x1000000000000001dc1c80,
                0x7ca1078cf9794af034e0128ac3010004053f15e32a2691ce])))
            (.node
              (.leaf 6192 (packHex 0 [
                0x4000000000000000602bcab65f188d494dd2a03dc00f2,
                0x746020018f3e508bceca046a01020003285cb7ca7ffb52f6]))
              (.leaf 6193 0x534e5ae8fcc6bfc16)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6194 (packHex 0 [
                0x20,
                0x52cd05cccbe258857c00083220100032a66fccb4d231bb4]))
              (.leaf 6195 (packHex 0 [
                0xa0000000000001,
                0xa95ff12a992f79e73cec90e18018a00d0d48e11103c152e8,
                0xa3832c4eb7004b800d688a0c003bd47780842ce1dee00006,
                0xe04060026a4a985ccc7ca7a4c105000392d06900b6067b1a])))
            (.node
              (.leaf 6196 0x72e578b2eb11c5f896)
              (.leaf 6197 0x20033c15a7646c4fee142)))
          (.node
            (.node
              (.leaf 6198 (packHex 0 [
                0x60000000000001e475a4f0f97cf97,
                0x9c49b26a1d82120155c30e0802a728bf80db6b7ea0600017,
                0xe040200056da4025d7870a5f808300031f26495c4b91a1a6]))
              (.leaf 6199 0x308304376feb291ca))
            (.node
              (.leaf 6200 (packHex 0 [
                0x60000000000002b425e5bdbbd9116,
                0xe6e7864621827581c7af0e08021b79acf81eb0be4d28001c,
                0xec40200024f1ab49c469853cc10300055e6a7a3868f2581e]))
              (.leaf 6201 (packHex 0 [
                0x80000000000008,
                0x623574b3ee3f08e537d04861e021e0162f60e0da28d0beb3,
                0x104c2bbf93803f800a0c0a080086101b63dec94e6fe80002,
                0x443040010b6c3f9ddc8923b780840002caf808dc0a09d35a])))))
        (.node
          (.node
            (.node
              (.leaf 6202 (packHex 0 [
                0x80000000000064,
                0x8ed89ea0410f85e702d053e22c29701f04c0e0d1892dadcd,
                0x91ca014b26004a000ceb0a080098a588d62cecc33a580002,
                0xb030400471576fcebfb44383c08400022f13b173beaa623a]))
              (.leaf 6203 0x2912efdb000920922))
            (.node
              (.leaf 6204 (packHex 0 [
                0x3000000000001275b3ce6d8117885c8c3,
                0xe79f15c1c781a582480405b42e6a6aa4b9260e780160002b,
                0x98502005fcd505a8ce41c83e81030002eaf5a3ad7443624e]))
              (.leaf 6205 (packHex 0 [
                0x400000,
                0x6455d3a6971366c3038d6a8c3186215c2251348040,
                0x55077354aae63523440002001840002583415c83565c1cc]))))
          (.node
            (.node
              (.leaf 6206 (packHex 0 [
                0x1000000000000000595021,
                0x4f3d90c9cd4917f02b200d31230100025aadf63c601248be]))
              (.leaf 6207 (packHex 0 [
                0x1000000000000000116c8a,
                0xd7b27b63917382101e60075b03010006ef420f4129e8126e])))
            (.node
              (.leaf 6208 (packHex 0 [
                0x4000000000000000acdb9027765f5e877cbe205a801c9,
                0x1460200119af2a658ca43e59410200044e5320cf2b66aae6]))
              (.leaf 6209 (packHex 0 [
                0x20,
                0x8ac6a0a9a40a9aa85400043820100026964997d18da8144])))))))

/-- Kernel-checked Algorithm 1 certificate for `6146 ≤ b ≤ 6209`. -/
theorem certChunk_096_ok : ∃ node : CertNode, verifyNode node 6146 6209 = true :=
  ⟨certChunk_096, by decide⟩

end Papers.arxiv_2406_06191

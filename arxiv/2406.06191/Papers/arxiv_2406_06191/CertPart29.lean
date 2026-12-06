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
# Algorithm 1 Kernel-Checked Certificate Part 29 (`6850 ≤ b ≤ 7169`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`6850 ≤ b ≤ 7169`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_107 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6850 (packHex 0 [
                0x60000000000777d0c08b6a25d9a0dfa6d,
                0xb09f1e02c803773b08081c5fcf8946a26dad41b401d80047,
                0x38506000e8aff402dddaaef981060002d30172b627454f20]))
              (.leaf 6851 (packHex 0 [
                0x200000,
                0x474a6d45bec2d5d2fa77a570c20c9c06c8547020,
                0xca2a27545baf11c980000e0182000353e52a37b14059c4])))
            (.node
              (.leaf 6852 (packHex 0 [
                0x107a96,
                0x61a25d0c30ced4000f60026282810005501bb5536eaf7c66]))
              (.leaf 6853 (packHex 0 [
                0x180000000002f1d001ab22975,
                0x84fc9765ba8295e25b642cc924030074ccd0191c67ef8742]))))
          (.node
            (.node
              (.leaf 6854 (packHex 0 [
                0x140000,
                0x5c180b40f96e9e58a1ccd75f2c7f0c080fcc052020,
                0x1a883f5af4c4bd4224d40981c200a455181,
                0x8075854ab5d9e3b2c0a5000356880800947c541d1343d93e,
                0xa82040005d56d8c0544c09cb40850003b88ad2ea45786a20]))
              (.leaf 6855 (packHex 0 [
                0x20,
                0x7ca7e54ed8ebe411c000041e2010004bdb764fdd65875e6])))
            (.node
              (.leaf 6856 (packHex 0 [
                0x10000000000017bee3dd633604fc5e3,
                0xbb7134e4106368855301018000000000000001e23bbc8581,
                0xe44fd532dd408e8026670c1001c700cc124ffac03ac80005,
                0x8430800161d54a196fb6ac218088000652868545a4b58b54]))
              (.leaf 6857 0x61b14238067fef126))))
        (.node
          (.node
            (.node
              (.leaf 6858 (packHex 0 [
                0x20,
                0xd257a033702e8eb3fc000b6020100020ff84851c49b7a50]))
              (.leaf 6859 0x54481fbb7359d90ca))
            (.node
              (.leaf 6860 (packHex 0 [
                0x298ecd,
                0x787a4269d74a6c201aa005e4228200024e01125196d0bc46]))
              (.leaf 6861 0x1000983eb30eb5be32f26)))
          (.node
            (.node
              (.leaf 6862 0x30b1e1493ee6f2e32)
              (.leaf 6863 (packHex 0 [
                0x8000000000003c7710d34079,
                0xfcf73a7ff832881094a0678d638100024bbd5734500ff06e])))
            (.node
              (.leaf 6864 (packHex 0 [
                0x60000000000014ad11f5df8b5df07,
                0x20e0713e27c32282aad40e08055fe0a72ad5e70602d00025,
                0xac40202ecdac4c4963f80339c1030002c02a58b06b4e6d32]))
              (.leaf 6865 0x187e0efe2e3ff1a70e)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6866 (packHex 0 [
                0x2000000000000000a61766,
                0xfe234f75a4c0717022c00936e30200024de2948df33eba0e]))
              (.leaf 6867 (packHex 0 [
                0x200000,
                0xdbf25316e02fdc8730187270dc0edc08ec807020,
                0x2cf11c407eba455594000102182000ad16cc9b4e2bfd386])))
            (.node
              (.leaf 6868 (packHex 0 [
                0x8000000000006e9d83f79b26ed6f66,
                0xf850da30c425843f6e100c0000000000000004086d17e90,
                0x2b47f349edc06900172a8a0800cbb52ded52ab4c2e080003,
                0xf0304006565fbff2dbe25081c0840006f0af37b1f61be9a4]))
              (.leaf 6869 0x1000a19d2bda7109d9554)))
          (.node
            (.node
              (.leaf 6870 (packHex 0 [
                0x400000000000000b1bdab9c6b4e7d4895c21207c00304,
                0xb86020015f3fe1451d85e1354102000541c23ab2c6f47b70]))
              (.leaf 6871 0x8585afde1ef5b85b4))
            (.node
              (.leaf 6872 (packHex 0 [
                0x40000000000000082572fd49ff6b729fb387607ac02f6,
                0x86020008de2289f06e04d45c102000c983445f8bf4f3a2a]))
              (.leaf 6873 (packHex 0 [
                0x1142b7,
                0x11ad71a62d6d7fc0126003304281000a5f050eef091cb562])))))
        (.node
          (.node
            (.node
              (.leaf 6874 0x37211527b750653c66)
              (.leaf 6875 (packHex 0 [
                0x20,
                0x25972a7685b8eab1b1c00134a20100107b002d5c393d561a])))
            (.node
              (.leaf 6876 (packHex 0 [
                0x147fa4,
                0xc858c16d0c4ff2a0148003d7e2810002ce7c811d1de41630]))
              (.leaf 6877 0x10004fe52ed05dc43273e)))
          (.node
            (.node
              (.leaf 6878 (packHex 0 [
                0x1000000000000004093fc4,
                0x2a7b1348ff1662b039601530430104e22c53041db4a2ae82]))
              (.leaf 6879 0xaa10f2f07a8e5d056))
            (.node
              (.leaf 6880 (packHex 0 [
                0x204dec,
                0xabcadfbb4552a6200d0001ca8283000225d4ddb84986d432]))
              (.leaf 6881 0x242be6c20ac4d90a2))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6882 (packHex 0 [
                0x60000000000006dabf49d9dfcf60f,
                0xb8a09e9623029a81f52a0e0805eae3907c49ceb3a0a8001e,
                0xa4402003f44f5498ffd9d32b4083000213b608c9aa3aed3e]))
              (.leaf 6883 0xb57af5f8cc7f3db3b0))
            (.node
              (.leaf 6884 0x10007771d711038207996)
              (.leaf 6885 (packHex 0 [
                0x240000000000000566428385467,
                0x43db565b54c126007ff70c180045c0663d304e7ac158000c,
                0x5440c005558d29aa26cd3f28808b00091bfb5c17f71abe66]))))
          (.node
            (.node
              (.leaf 6886 (packHex 0 [
                0x80000000000001dbf10410b6,
                0x4afbb8eb8ee886506a803b65a38100029df8302137bcb708]))
              (.leaf 6887 (packHex 0 [
                0x140000,
                0x30e55eec277335683f13fdbf7c780b1e0dd8d72020,
                0xd0a20eda9a192d3c3168f81a70093df181,
                0x801a32837c72b62be717000315880c005596074be3424e8e,
                0x98206001bd33ccb51ccbd99f00850065bd82deb18e446be2])))
            (.node
              (.leaf 6888 (packHex 0 [
                0x1400000000068cb8acbff0cac2c9,
                0xd2a4c43c22628b1e95fba1922400000000000bba1c4c509b,
                0x9d63330639ca145f07ff07fff92040000000000000458ff3,
                0x50fb72af5a79ccd7185b05c002e948387000000000000000,
                0x74cc12a4d804fadc69a95021200879c30606c1714f3c8b36,
                0x31b00a00be0018ac285004fc03a735635b926a200023e102,
                0x80105d11a3f7e39f83d3000034061400753f0f4dca8b0aef,
                0x9820a00147a068dc124efcfb408a00e21107f1ce1b73ec66]))
              (.leaf 6889 0))))
        (.node
          (.node
            (.node
              (.leaf 6890 (packHex 0 [
                0x100000000000000,
                0x78aa87018df71449e48668a16c17000ba590e1874e8112bc,
                0x210a1b6fdf802f80062b0a1400138eb881705ead0e580001,
                0xa030a00028a7c953a47c726f8089000328e2c5248b41f822]))
              (.leaf 6891 (packHex 0 [
                0xa0000000000058f6db84f4c39f09d7,
                0x6a66ace3c058f86ed1b10100000000000000095c380d4862,
                0x96c808b4edc0d38049f50c0c073030ab1bf35a322cc80018,
                0xac404000cfd4b63c0c72ee95c105000586ffce54d56626e6])))
            (.node
              (.leaf 6892 0x40fcb611353bafbee)
              (.leaf 6893 (packHex 0 [
                0xc0,
                0x36c1f7148563e8cac400062a20b0002aa37bc6661ab3e22]))))
          (.node
            (.node
              (.leaf 6894 (packHex 0 [
                0x800000000001a9ffb7b01809,
                0xf4443b3f146b8df13fe1733684010002111cdb8e91bc0a42]))
              (.leaf 6895 (packHex 0 [
                0x11c465,
                0xac2447786be0cbc01240032ae2810010ac6748196f35341c])))
            (.node
              (.leaf 6896 (packHex 0 [
                0x1000000000000002686a9d,
                0x5e96c847338811b03fc019404301004cfae60a14a51eecb2]))
              (.leaf 6897 (packHex 0 [
                0x1b3b30,
                0x8d23c9110ca02da01860051a628100048fa6d1167eb7c860]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6898 0x612bdeaff475c8982)
              (.leaf 6899 0x55b13093ae481a0d2))
            (.node
              (.leaf 6900 (packHex 0 [
                0x40000000000000076d3f00154a4059de16ac2074802b6,
                0xf46020038e6e2f222da5912ac10200024753310fd12bb046]))
              (.leaf 6901 (packHex 0 [
                0x4000000000000000a823881f31d1ef99ffd8e03d800f0,
                0xcc60200165ad320cfea0a4e441020005cd0a6235eb00f8d4]))))
          (.node
            (.node
              (.leaf 6902 (packHex 0 [
                0x4195009127d089912e83c02180057,
                0x245020001b12308dccc3ec7a8102000205561738c061e7dc]))
              (.leaf 6903 (packHex 0 [
                0x200000,
                0x47382a096801b4a7a6476b27124162011518c7020,
                0xdc72c4192c7986ac40001681820009ac9781dbbf230772])))
            (.node
              (.leaf 6904 0xd2e67b01a6cea38f6)
              (.leaf 6905 (packHex 0 [
                0x40000000000000170d30f6ca65a9b38549a7e078402de,
                0x4602002e1510bf99f2759d0c1021055494fa7f21e9aa582])))))
        (.node
          (.node
            (.node
              (.leaf 6906 0x37ba372bcf374b100)
              (.leaf 6907 0x4d2c243aac61aa68e))
            (.node
              (.leaf 6908 (packHex 0 [
                0x80000000000004,
                0x4763a5da39e6c19dc798c3a20825901a5bd0e0c650610aa3,
                0x82a781ae40044800b618a080054e111d5cdb9b6e6580002,
                0x74304001a3ab91bc80d2ca2840840002a67c668243fe03de]))
              (.leaf 6909 (packHex 0 [
                0x3000000000003544a52f26a10b0be2604,
                0xab391c428c82ff5908040c7e44e0b6cd5fc3d6e801c00040,
                0x9c5020007c95ea518a8f9db081030003e6b7f2f3c96938b0]))))
          (.node
            (.node
              (.leaf 6910 0x3cfee95c1d5e166d8)
              (.leaf 6911 0x210a9795f28e04afe))
            (.node
              (.leaf 6912 (packHex 0 [
                0x20ae10,
                0x3edab03214719ea00e40021ae28300043afb7372ffb55054]))
              (.leaf 6913 0x2bd109756cadfd7f2))))))

/-- Kernel-checked Algorithm 1 certificate for `6850 ≤ b ≤ 6913`. -/
theorem certChunk_107_ok : ∃ node : CertNode, verifyNode node 6850 6913 = true :=
  ⟨certChunk_107, by decide⟩

private def certChunk_108 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6914 (packHex 0 [
                0x200000,
                0xe3b0eb4eb5ea270d06cbe2f71641d341b7f448020,
                0x1635f9aa6537e49e40001c618200083e035f68ef85f0b6]))
              (.leaf 6915 (packHex 0 [
                0x200000,
                0x28576d0c6f332257846b35d0b80b9405e12c7020,
                0xf4bcd9361fe0645b40000d2182003e382c25729d331d82])))
            (.node
              (.leaf 6916 (packHex 0 [
                0x140845,
                0xf36ed4a9fef84da00fe0027fc2810003618241681d394b3c]))
              (.leaf 6917 0x10004b3b2d259bd71302e)))
          (.node
            (.node
              (.leaf 6918 (packHex 0 [
                0x200000,
                0x1e0027e8dea7db0d135711610ea10400a5b687020,
                0x2ca23d993da0e2fa2400011618200023532b20eb7d96da6]))
              (.leaf 6919 (packHex 0 [
                0x13fe68,
                0x1a8544704dc2ee6016000448c28100066051037657020580])))
            (.node
              (.leaf 6920 (packHex 0 [
                0x400000,
                0xe251b2765d29cb55d9a83d9f51da2ba035a8cc8040,
                0x2635f5d68f40c3fc1c00027a18400044af02bd5804c7aea]))
              (.leaf 6921 0x24670a15992ee9b8c))))
        (.node
          (.node
            (.node
              (.leaf 6922 0x100024b14f40f5eefbf76)
              (.leaf 6923 (packHex 0 [
                0x3000000000009fa24c59f2d32d749af2c,
                0x53bb1da2b903589bc8041db84dfdb38653ce12bc01d40045,
                0x88502002d7d9c83ed100cd0fc1030007455e3180ec6b7ea8])))
            (.node
              (.leaf 6924 (packHex 0 [
                0x600000000000244f754e73192f1be,
                0xded34c4e29834e02e97e0e08078722a7080e016977180027,
                0xec402000022d6d3b5145cfcac103003d9dc9df28158374a6]))
              (.leaf 6925 (packHex 0 [
                0x100000000000431b6ad95f99e,
                0xdd6632fcf88e1145617dcfc402000761d1da164c06f2c6]))))
          (.node
            (.node
              (.leaf 6926 0x4ecf0b076571df620)
              (.leaf 6927 (packHex 0 [
                0x30000000000107802cdf5321d75cda926,
                0x1f431a02454278a848040d8adfff26877a67e6f0019c0038,
                0xcc5020007b5589cc1b5b643ec1030590ac8b5b4367d9cb12])))
            (.node
              (.leaf 6928 (packHex 0 [
                0x800000000000b80a8dc90602,
                0xab2cd9411108d412b214be704010004c0c67f6094bbc0fa]))
              (.leaf 6929 0x100038ae246139fa90dae)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6930 (packHex 0 [
                0x80000000000017395efaa5764bee1a,
                0x6eea3261fc24a01941b0e0c0000000000000004bb67fa71d,
                0x24e079d301c043800b058a0800ca425ad7eec18f6a400002,
                0x643040001cabb3fb675637f40084004d8874395e07f75cf4]))
              (.leaf 6931 0x5f869e41eca1943d0))
            (.node
              (.leaf 6932 0x10002137878ea31daea1c)
              (.leaf 6933 (packHex 0 [
                0x200000,
                0x1e3cc5a67f4ee36bb67611a34f20030bc40855c8020,
                0xf2aed8c1533744c2180002b61820003677721379c428164]))))
          (.node
            (.node
              (.leaf 6934 0x20f749cc786fa9682)
              (.leaf 6935 (packHex 0 [
                0x600000000000255a47cb462761a91,
                0x252d9ce28c33d82d13a8e080d663ac514d8283855100027,
                0xc4020004ec36e7b71292a03c10300091d5fdca305e790a8])))
            (.node
              (.leaf 6936 (packHex 0 [
                0x200000,
                0x2dde272347538b54f6f1acd0c00c6006933c7020,
                0x65569440889545c800000de18200043f4ef7f4c3c146be]))
              (.leaf 6937 0x63db3b238ca0741ae))))
        (.node
          (.node
            (.node
              (.leaf 6938 0x10002bccca110959ac6ae)
              (.leaf 6939 0xc3aea5f0ee463f436))
            (.node
              (.leaf 6940 (packHex 0 [
                0x80000000000000002d85ac8ca5479d363120a038000cd,
                0xd8506000f20ef923255b9f48c10500024eebe2a536f223d4]))
              (.leaf 6941 (packHex 0 [
                0x113d6d,
                0x1a07217c95869c6012e00353028100024013578a866a83d2]))))
          (.node
            (.node
              (.leaf 6942 (packHex 0 [
                0xc000000000000015fddef797a3,
                0x192e585bf9c0d8804d0c8c080065c396aa2546916e580008,
                0xc8404000c828a55d6f30573cc083000871917bd87a9ea838]))
              (.leaf 6943 (packHex 0 [
                0x106c7f,
                0x5a99eede3aaed7600d8001e9a28100158f6148e40867afa2])))
            (.node
              (.leaf 6944 (packHex 0 [
                0x100000000000006,
                0xac0c96bd3f19dd73546c23e2482c4822a860e1aff730d37a,
                0xc283f41132804d800df90a140073f6efa30d70f9e2680002,
                0xd030a0018481f4db21bb3180c08800031d058e5a22cfea42]))
              (.leaf 6945 (packHex 0 [
                0x8000000000000410b83fe296516de9,
                0xcd42b2e200250819bd90e0c000000000000000418d2a4358,
                0x3d1ade678ec044000b2d8a080026fbd2ae3edda718380002,
                0x6c304001940036ba545fd5fc00840002a21dc2be5d59e0d4])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6946 (packHex 0 [
                0x20,
                0x2797aa9509c8e0b91800041e201000338fe26d45c6b8116]))
              (.leaf 6947 (packHex 0 [
                0x100000000000000036fd44,
                0xf071af600b00cf102d000e22c301000e68ea324520761f46])))
            (.node
              (.leaf 6948 (packHex 0 [
                0x101821,
                0xc664b692b67ab800aa0014b8281000c7dbd0f1b49fe8e42]))
              (.leaf 6949 0x5000272c7a1f9dceb72b6)))
          (.node
            (.node
              (.leaf 6950 (packHex 0 [
                0xa0000000000004c5427d5e4150fc5d,
                0x79c17d21d020401470b8e100000000000000006c6b07b5d2,
                0xf9a6d48a87c05d80131f8a0c00fe9ea50f00cdf2e6680008,
                0xf0406002af60095ead6fe922010500107842861af7c47e76]))
              (.leaf 6951 (packHex 0 [
                0x20,
                0x15581d0174f065fe864000dca201000817e06a5dca83cae2])))
            (.node
              (.leaf 6952 (packHex 0 [
                0x10000000000000003b1c3c,
                0x320f1a5cf51d3a10246009ed030100039fb108bc36229f74]))
              (.leaf 6953 (packHex 0 [
                0x600000000000344c9ff044383bc33596f,
                0xa0cd180207c20d52c8085463af8c58cb3be9bbdc01800032,
                0x2c50600344cde31d318ee7db410600024f5b2be50931b16a])))))
        (.node
          (.node
            (.node
              (.leaf 6954 (packHex 0 [
                0x20,
                0x399991ce45a98bf8cc0008042010002f3cbbfdc43514b02]))
              (.leaf 6955 (packHex 0 [
                0x8000000000000f2fe76e364b,
                0xbd8a92532ec08820968069a80381000567ef4baf4415eb2e])))
            (.node
              (.leaf 6956 (packHex 0 [
                0x40000000000000002d16e14431407e740a9ea0468012c,
                0xec602000d5d5966ea62efb11c1020004fb52f3159c3a983a]))
              (.leaf 6957 0x20003db5279cd5b180452)))
          (.node
            (.node
              (.leaf 6958 (packHex 0 [
                0x57440c4cf45c58f5e2a1002d80092,
                0x405020017eb3c5e7645aa4c3c102000b9879fc09b64b1cc6]))
              (.leaf 6959 0x389c91bd91b2f1e2e))
            (.node
              (.leaf 6960 (packHex 0 [
                0x80000000000024,
                0x24f6250b91c44850398470e2b838c0346b28e0f514949e88,
                0x5418d7d756805d80130e0a08018403905071a8718be80003,
                0x74304000019a4081ea82423d0084000e2b2340c0e1646a68]))
              (.leaf 6961 0x2a61a03d0464036d72)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6962 (packHex 0 [
                0x536c8c467f5aecb09ed5c03b800e2,
                0xfc60200159c0cfde39160ce14102000208d83f85c6be124c]))
              (.leaf 6963 (packHex 0 [
                0x60000000000000cd9364dd82d728b,
                0x9fbf4a861a01b980fc150e080288b4f41dc567fdc7080013,
                0x5c4040036f24de9429f54446c08300104466e2b067bf0ffe])))
            (.node
              (.leaf 6964 0x2addeae8d1d4e53f4)
              (.leaf 6965 (packHex 0 [
                0x318656,
                0xe0c0d1c242a92f600d6001e10284000277b277ac8a6fba8e]))))
          (.node
            (.node
              (.leaf 6966 (packHex 0 [
                0x20,
                0x16f4c0aa7006f8737ac0012982010008a916af4096e2e11e]))
              (.leaf 6967 0x30434ee94224d4036))
            (.node
              (.leaf 6968 (packHex 0 [
                0x800000000009baad2efcead364dd7d,
                0xc0276be4586d589c4c2900c0000000000000018e96656990,
                0x7bdaefae944099002b3c8c08000681fec98570b84e780005,
                0xf8304000268f086a413cc2d1c0840003d6efbdb9716e35a2]))
              (.leaf 6969 0x685b7d0416d7ce3bc))))
        (.node
          (.node
            (.node
              (.leaf 6970 (packHex 0 [
                0x40,
                0x35ec464186515c13dc00035818300027444e6f5c0b49f66]))
              (.leaf 6971 0x238b116a7c45de7ea))
            (.node
              (.leaf 6972 (packHex 0 [
                0x2000000000005c1c9073db3173fc7440cfaadc6,
                0x588cc095faa2038000000000000240d4362bdc983586eb56,
                0xdb858058002b3b838600000000000000029acc9e80edc60e,
                0xd848d701b80063b228500b893fdec9e92a84f1000072f102,
                0x129027309745fc3a6c000084861000eb6d2bc2595d1a6b,
                0x9020a020b34e1908880a47934088000259f10f40d33a50d2]))
              (.leaf 6973 0x10003558b32b5b94a8b1c)))
          (.node
            (.node
              (.leaf 6974 (packHex 0 [
                0x80000000000033e5409a3354,
                0x6328b6d2613f89c0c300a2be4381000803d84f1aa2be79ce]))
              (.leaf 6975 (packHex 0 [
                0x300000000000cc40ff12a178d2bb98c5f,
                0x8ac720030bc408594804285da4cf8d01e209bc7c01f8004e,
                0xb4502000ce7b10373d7bb11e8103000414c903f5b15a30ae])))
            (.node
              (.leaf 6976 0x1000324885844749c074c)
              (.leaf 6977 0xa30fae7949aa5413e))))))

/-- Kernel-checked Algorithm 1 certificate for `6914 ≤ b ≤ 6977`. -/
theorem certChunk_108_ok : ∃ node : CertNode, verifyNode node 6914 6977 = true :=
  ⟨certChunk_108, by decide⟩

private def certChunk_109 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 6978 (packHex 0 [
                0x100000000000000b6fe11a,
                0x7db28e53538bfd304f0024170301001362c3ee4c6fa94c62]))
              (.leaf 6979 0x813f2e1969abf0104))
            (.node
              (.leaf 6980 (packHex 0 [
                0x80000000000000009d18bdfc9a5f3b06b191e04500122,
                0xe460600110e28c2c9360d4da41050003f24dc457fcd50d9a]))
              (.leaf 6981 (packHex 0 [
                0x60,
                0x39475e802380371fb40007d620500037f2a3d9e585bd18a]))))
          (.node
            (.node
              (.leaf 6982 0x13e79d9fc8510c1180)
              (.leaf 6983 0xc0ef3323cd66f91fe))
            (.node
              (.leaf 6984 (packHex 0 [
                0x80000000000561aadaeb1e53541136,
                0x7622a3a3cc5a287157c100c0000000000000015420fa7f6a,
                0x9d7a088e1cc0848021f90c08002d4b36e7b50e3d26c80005,
                0x14304000d671cbbd57d4ef9e00840003d4a2e9eae6055f7a]))
              (.leaf 6985 0x2c946e3326f61eeb6))))
        (.node
          (.node
            (.node
              (.leaf 6986 (packHex 0 [
                0x10000000000000003d789d,
                0x484417a30f22d5f0246009eac3010005ff6ccb0c0fe9abba]))
              (.leaf 6987 (packHex 0 [
                0x3000000000000b6a7724c54eb48b057f3,
                0x6abb1681da41c2ff080408f1ae28883a6ae1b67c0168002d,
                0x5050200109f28902659e7e7c01030003437d2a06fead6460])))
            (.node
              (.leaf 6988 0x2d309a90237fd0d3a)
              (.leaf 6989 (packHex 0 [
                0xc0000000000000dc8b7a511083b89,
                0x897e2c5a15014b009c170e1001cf72375e0298a9ab90000e,
                0x1040800294746ad7cf1de957c0870006fb1cbcbd1526844c]))))
          (.node
            (.node
              (.leaf 6990 (packHex 0 [
                0x1080fc,
                0x985962013cd2ca00d4001dba28100046fbf06d04284b2aa]))
              (.leaf 6991 0x3b27b59cf483bc92c6))
            (.node
              (.leaf 6992 (packHex 0 [
                0xa000000000006cbccafc558f1d6537,
                0x7de159e2d03b48385c110100000000000000021c0a69229a,
                0xfea9557f67c098802b098c0c00c59587cc716a0e41f00010,
                0x6c406001a9e17195cc3eb1b9c1050006afbac309f9c3b5fe]))
              (.leaf 6993 (packHex 0 [
                0x40000000000000010da18bd701febd037f25604dc0163,
                0x5c602000140ace73b7f1005081020006c3d36a0327578650]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 6994 (packHex 0 [
                0x800000000000000373802c1d6f1fce410c08e05fc01f6,
                0x486040035f6f46f031e6508dc1050010989bdccfae1e8e66]))
              (.leaf 6995 (packHex 0 [
                0xc000000000000065e8abef5f30,
                0xa379f1aa9ec1448097348c080135d541e4009af97218000d,
                0xc4404000e7142f7aba6797c5c08300db72ac9336a3e818cc])))
            (.node
              (.leaf 6996 (packHex 0 [
                0x20,
                0x3c3aa78356085eb5d400038c1810003cfcaa99437cdcdda]))
              (.leaf 6997 0x3000b58d649e87ad0d890)))
          (.node
            (.node
              (.leaf 6998 (packHex 0 [
                0x800000000001cd303543d803,
                0x5f8564c14d118a20cde0b22183810003383e364be532b036]))
              (.leaf 6999 (packHex 0 [
                0x1000000000000004535f72,
                0x2792bf921719ff903d6017b00301000207d711883cc3e3ce])))
            (.node
              (.leaf 7000 (packHex 0 [
                0x1000000000009bab4601beed92a2fd9a173cb651087,
                0xde20a101c00000000000598cc3af6975ca1a24177ad4c4,
                0x284dd037e5f1c300000000000000075368152c0eb02d5081,
                0xea816700708818284d8e8219a2e8d3c70fc0067000e28142,
                0x75888c93e65c3026b0000e40610002bd6701511d511b3,
                0x18208002eeac7fc179584e48c088000bdca0638b822c72d2]))
              (.leaf 7001 0x8700089ee86a4301a))))
        (.node
          (.node
            (.node
              (.leaf 7002 (packHex 0 [
                0x10000000000000001cd6df,
                0x7954b4abbb7cb2d02a400cc0e301000332f969e00871cf62]))
              (.leaf 7003 0x2b16bcb5f490b1a4c))
            (.node
              (.leaf 7004 (packHex 0 [
                0x80000000000007,
                0xba8ba61035bb62b34e0726226c304027f8b0e0e0f2e4b30f,
                0x8f4f32873f0053000f8b8a080045aeafd8fe6816f8300003,
                0x43040021e6a4ba4c6073034008400f3063ba190c9b487c2]))
              (.leaf 7005 (packHex 0 [
                0x180000000000000ef4033b733,
                0x74ca0ad7db1d857055c0295d6383000815a15d2714788f80]))))
          (.node
            (.node
              (.leaf 7006 (packHex 0 [
                0x80000000000011,
                0xa2aecbff1062470030e8ece2d03b70389bb900e554602330,
                0x62da6c0792006100142e0a080010e5a7abe31b7874b80003,
                0x98304000d6e6c56ceba1ecf6c0840002067a3848030356c0]))
              (.leaf 7007 (packHex 0 [
                0xc0000000000000069718517bdb,
                0xde0439109dc0d280498d8c080055d32b1972a19063680008,
                0x8440400062dd1ba9bcc258a800830002754232d254dc256e])))
            (.node
              (.leaf 7008 (packHex 0 [
                0x1800000000000000c1f49a99bd5,
                0xdbed2ce08e40d8004ca88c100028dc0d59ce672412e80008,
                0xc0408002c418e4c313b87b47c0870063535a23a401885f0e]))
              (.leaf 7009 0x2f63c3e4c613f1198))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7010 (packHex 0 [
                0x21a6c9,
                0x15f831d26737d780104002994283000369193d0e0bf51f22]))
              (.leaf 7011 (packHex 0 [
                0x4e40698f95b64c7ec142402dc0092,
                0xcc502000857bb95a8f30209dc102000df5f62a6ea164e84c])))
            (.node
              (.leaf 7012 0x534a086bbf4829094)
              (.leaf 7013 (packHex 0 [
                0x40,
                0x17cfc0d80672da5bc000039c1830002ca1a7445b9789962]))))
          (.node
            (.node
              (.leaf 7014 (packHex 0 [
                0x1c000000000006469ec49eda5aa09b722e1afc5,
                0x8874906d982203000000000000009315d89ea5f7f476340d,
                0x2581fb00c8641828aabd8afd916761d8747008a0016e6142,
                0x1dd649ac758c5e13ad00014e88100096058ecbfdd95650,
                0xd82080001849336545edba11408700049c421f79d5ec4930]))
              (.leaf 7015 (packHex 0 [
                0x121505,
                0xc4820fbe1e5b27e01200031822810003b9bd37c6fbd87efa])))
            (.node
              (.leaf 7016 0x10007d52a4b08ac33b062)
              (.leaf 7017 0x1ecf79c96926f5d038))))
        (.node
          (.node
            (.node
              (.leaf 7018 (packHex 0 [
                0x80000000000002,
                0xb1a46edaaf842a80085e621bc1e78129420e0c2b0c2ecf0,
                0xdc251de97c803a8008c00a080010480443ad07f56fb80002,
                0xc304000921c3e2daba9abc980840002c5fef681a63c39ae]))
              (.leaf 7019 (packHex 0 [
                0x103ff2,
                0x7a73a2624788e4e00ce001c262810023a79b7b265222fdc0])))
            (.node
              (.leaf 7020 (packHex 0 [
                0x800,
                0x142b2e66cdf3654aaa186a098c0443cc6040,
                0x1a6d95aa79e2d4c78c0000b218400031e36ccdd30d7f64c]))
              (.leaf 7021 0x100153fa8c804f72d7740)))
          (.node
            (.node
              (.leaf 7022 0x21116740eaa24ac3a)
              (.leaf 7023 0x2bfc051b06b95a93e))
            (.node
              (.leaf 7024 (packHex 0 [
                0x6000000000000058968ad09f528a0,
                0xb3980eda16016000accf0e0800a1d199c0d3725f4a68000f,
                0xc4040018225b852e260133a4083000202deaf23642e09e0]))
              (.leaf 7025 (packHex 0 [
                0x40,
                0x17d3ff1b013462a20a4000ec2203000870f2413600132118]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7026 (packHex 0 [
                0x103363,
                0x9c5b4a42bcc7ba200b400166e28100028a2d9f9bd19f12aa]))
              (.leaf 7027 0x5398915cb55d761ee))
            (.node
              (.leaf 7028 (packHex 0 [
                0xe00000000001fd2,
                0x50d0d65c3002ca60c14f8642c66f88d6ad10180000000000,
                0x20ec255e4503ebe8ce54146c31833a01c3a21c28000000,
                0x137fe60523d4fd7a6b96b80cf002d121420033f2,
                0xbac2ba98b1808600023f881000869ccacc71c4a6d5280001,
                0xc8308001a806cf6b8616b698008700028a0b0f8fc16a955a]))
              (.leaf 7029 (packHex 0 [
                0x40000000000000027afd9c8b1c8dae909e82e05c001d6,
                0x3c6020002907e5ed57f22752c10200034c7b77aa0371bc50]))))
          (.node
            (.node
              (.leaf 7030 (packHex 0 [
                0x80000000000003d29b909c94,
                0xb28fb43737a187207d404dd2e381000210b237e83ad544f2]))
              (.leaf 7031 (packHex 0 [
                0x40000000000000002169007e018f9aa895c22033000b0,
                0x60502000e552ac3e61a049c0c10200064d24194b3f09c172])))
            (.node
              (.leaf 7032 (packHex 0 [
                0x180000000000,
                0x47aecc6dd8a726ecb5ca59dc3883e30267031c28000000,
                0x1d9405bd7772fd5619dff80f2003a4c1820008c3,
                0xbd2e4d3a0c69580002c3080c0029fcb3bfec91482bc80002,
                0x1830800270814940ad2d69dfc08600024052f6e1b177511e]))
              (.leaf 7033 0x1000b809b16fe33f9c2be))))
        (.node
          (.node
            (.node
              (.leaf 7034 0x2d2dfce4d669d0a6e)
              (.leaf 7035 (packHex 0 [
                0x180000000000,
                0xdb9f7515f4f64fc1bc3e75143f84900323921c28000000,
                0x3f093a745b16cf5d785bb81140048da1820143c6,
                0xe7781e480157db00034d080c00bc6362ea97aa30e3480002,
                0x6430600265e117ebf9d7f4230086001ad209d84b2ad2b62a])))
            (.node
              (.leaf 7036 0x2f989757841671694)
              (.leaf 7037 0x20002a7b1c27468a6faea)))
          (.node
            (.node
              (.leaf 7038 (packHex 0 [
                0x60000000000004d5f31a8ad43abb8,
                0x7a941f662442be8223118e080719eb8516f0138614b80020,
                0x74402002913d4d846b8e7bfb4103001e981d9a762bfe3d74]))
              (.leaf 7039 0x3e7545687d22e7e00))
            (.node
              (.leaf 7040 (packHex 0 [
                0xc000000000001fa8bad2904fe94a1,
                0x9b89feae28032982b48c0e1005fa8e52ef5b5904e3600025,
                0xf8406000dc2f14a45b7a9c2e010600039e043f3b84ae69c8]))
              (.leaf 7041 0xe779804e3ec3b4638))))))

/-- Kernel-checked Algorithm 1 certificate for `6978 ≤ b ≤ 7041`. -/
theorem certChunk_109_ok : ∃ node : CertNode, verifyNode node 6978 7041 = true :=
  ⟨certChunk_109, by decide⟩

private def certChunk_110 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7042 (packHex 0 [
                0xc000000000001bd,
                0x3420d74a3e49261dcc037a2d03b68388c390140000000000,
                0x14047c5ecef1e37c1553c740cf8047a48c1013db635f5,
                0xc6e6c2d01802d0005ac0a0c003856c8da1c5580f1c00003,
                0x98306002ceda967968d0c27ac106000298dee4b3f82d1d3c]))
              (.leaf 7043 0x22288c14f6e7e72e4))
            (.node
              (.leaf 7044 (packHex 0 [
                0xc0000000000234d,
                0x86892686fe84fb263ee1633447804cfc710140000000000,
                0x177920a667f82c452a2aa9c0f2005ca60c101f3788bf9,
                0x4927e5cebf80330006f78a0c00d05d0d55ec4a80d8a00004,
                0x30306001c4ee8c755e29a52b410600049f064c88f8fed9c0]))
              (.leaf 7045 0x500095335c4fa14b8f1d2)))
          (.node
            (.node
              (.leaf 7046 0x62ad6db6820768a02)
              (.leaf 7047 (packHex 0 [
                0x800000000000afe9ff76df19c48530,
                0xd4e8e7e41c650088e9a900c0000000000000026714e92da7,
                0x2993309e6bc0900027210c0802c6fe1ee2ceedd53b180005,
                0x9430400b4f1fc679cad40d19408400030d1daf4bda8e39d2])))
            (.node
              (.leaf 7048 (packHex 0 [
                0xa0000000000000,
                0x5cb94685b04ce6ecbae829e16816b00b62d0e1079e16b304,
                0x8b75e5967a8046800bf80a0c004863fb84e0714acba80006,
                0x4830600083403aea28cd797c41050002ecf040b491b52b18]))
              (.leaf 7049 (packHex 0 [
                0xa0000000000000,
                0xa3be2e7e28f07ada929b3de18c19f00e39b8e11ce8af8f1f,
                0x60358dba1004e800e4d0a0c01b557ff51427e53ad680007,
                0x3030600086c548f498b16416c10500037c49650f62692870])))))
        (.node
          (.node
            (.node
              (.leaf 7050 (packHex 0 [
                0xa0000000000001,
                0x76c2ed03ee379c428923ce21bc1e481264f8e11c28a1a8e8,
                0xc5f96eb54d80590011910a0c005be606e44f436289f80008,
                0x60406000e842445cf89e1fcf010500022a1fb8dbf2d73396]))
              (.leaf 7051 (packHex 0 [
                0x200000,
                0x3e2d797365ed36aa1c7f0c8631aa25a029ee948020,
                0x20112fe988961b4cd0000230182000238f75ba8cc286c7c])))
            (.node
              (.leaf 7052 (packHex 0 [
                0x140000000000010e3483622690faf44,
                0xb21a6ae2502d70242978e200000000000000009d768e2ab0,
                0xbc0e86f737c07b801e2b0c180164f4a1590ec3d20778000c,
                0x9440c00112e386309c6e96b7410b00238911f9e5f09e53f6]))
              (.leaf 7053 (packHex 0 [
                0xa00000000000343a79b1d38789f24a,
                0xf38269a2d83c903a6a4901000000000000000282689058ab,
                0xe61b2ac816c09b802c468c0c00adbcc54fd6b14826e80010,
                0xc44060014684424acfd84d37410500068c9ff76c62cd4550]))))
          (.node
            (.node
              (.leaf 7054 (packHex 0 [
                0x140000,
                0x5ac44f4e8f99199ccc8aa1680c7a0b5c0e5a892020,
                0x12cd620bf7c9285227834e81ae009810181,
                0x804f09ce5ec0b996fe8d000325080c0189f7b39370b5bb12,
                0x50204000247b86d01b7696ad40850005ff3ec5b04ede61f4]))
              (.leaf 7055 (packHex 0 [
                0x2400000000001fde9bdca5ba,
                0x50bd366331b4c460082708427020400000000000007b3879,
                0x8a323b6b4bab131f985c05da02fe68387000000000000000,
                0x875339f7ff8869d5d712f0218008ae430607e35d0a93dcd5,
                0x32e6d600c000192c2850020628f23fc433e7726000247102,
                0x80022686a50aaa0963660000348614002d778d6559a91c8f,
                0x5020a00050cef0d1a30c223b8089000916e784e7339295b2])))
            (.node
              (.leaf 7056 0)
              (.leaf 7057 (packHex 0 [
                0x100000000000000,
                0x622476860b31a447037a47e17017680bfa10e18186ecbabc,
                0xa89ebb4570003000064b0a140083fe383e16d72b93f80001,
                0xa430a0025813c4a671cf2d7280890002662d542d8466b548]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7058 (packHex 0 [
                0xa00000000001870c7848e647b58b4f,
                0xe6af46a3d05ae872df61010000000000000017aed757c070,
                0x55c51d8291c0d7004c0d8c0c02fdc51dce561b9421c00019,
                0x2c4040002bdc106ee7c538f70105006a0e759d3fc8472e50]))
              (.leaf 7059 (packHex 0 [
                0xa000000000004120f1ea0be3334b13,
                0xe2fde322d83c983a72c10100000000000000075b324193d3,
                0x533a949f3bc09b802c4b8c0c00c3dbf40fc16416b0f00010,
                0xc8406001a9d7bd730491a6d8c1050009eaf151bbe676c5be])))
            (.node
              (.leaf 7060 (packHex 0 [
                0x14000000000001eabc625411b7b361c,
                0xb8fe27e2502d70243078e200000000000000023f25da78cc,
                0x9a12e54fcfc07b801e2f8c180305124222273c971800000c,
                0x9440c00131ff7a68b87167d7810b000343b7d1189c917d3e]))
              (.leaf 7061 (packHex 0 [
                0x18000000000006d4d977035ae,
                0x254d8e8371ee8a10cb60ae8f23830004c595fd2bae3c5c36]))))
          (.node
            (.node
              (.leaf 7062 (packHex 0 [
                0xa0000000000001,
                0xb470ed1d3b59ead746adda61bc1e48126a50e1244279c8a4,
                0x82eed3f3bc80590011950a0c004e2178d7fd3e03ad900008,
                0x6440602e59bc9d12749975cc4105000a39eda95dcf9a514e]))
              (.leaf 7063 (packHex 0 [
                0xa000000000000102b83c3a6a80c336,
                0x507789a18c19f80e3e88e1000000000000000046b9e80adf,
                0xcafdb166e1c04f000e510a0c004d30ce146661e9ef800007,
                0x303060081d86e48d47566cab41050003a0a45fa85c2f1652])))
            (.node
              (.leaf 7064 (packHex 0 [
                0x6000000000036cdc3c,
                0x7f1e3149f84486ca28b2463a3c56d07080a0000000000000,
                0x36fb0ae85640b939328461a16816b80b6738e112f4b25088,
                0xb37b3995928047000bfb8a0c010be0ca677ea9930fa80006,
                0x4830600211fc20a4187237cd41060093a2b6bd7dbda3e8be]))
              (.leaf 7065 (packHex 0 [
                0x3000000000007ce2e085808afb6792f08,
                0x2e3720e3290449a208049fd3adc54415c4747ae802040051,
                0xec50200085d1b4dacb024d050103000635a9c41e7ff079e4])))))
        (.node
          (.node
            (.node
              (.leaf 7066 0x2919fb31381499c0e)
              (.leaf 7067 (packHex 0 [
                0x10b879,
                0x761f4c9adcd47c400c200196a2810002db63e50d22d6cbf2])))
            (.node
              (.leaf 7068 (packHex 0 [
                0xc00000000000c5b,
                0x1802d2ff36aa353377405633847984d34610140000000000,
                0x1d5afea9f00e1b4a2f872dc0f2805cdc0c1018899d5e6,
                0xa52ffb002400330006fb0a0c00065f6ea9267bfc29c80004,
                0x303060048c79ad8cc1bbd5814106000320e8ae73690efe80]))
              (.leaf 7069 0x1000a42369c9fe545bdac)))
          (.node
            (.node
              (.leaf 7070 (packHex 0 [
                0xc00000000000469,
                0x26d0638933306764a98d9e2d03b8838bc310140000000000,
                0xc8d8a72a05fcf5eab6f31c0cf8047d58c101c27ab484,
                0xa0f0c32c9c002d0005af0a0c003add3aeb7f0a60a3d00003,
                0x9830600ee02bfcfd074b34204106000e091cdd88958853d4]))
              (.leaf 7071 0x3c935b2fd959bfc7a))
            (.node
              (.leaf 7072 (packHex 0 [
                0xc0000000000026cbd8362edace4af,
                0x90014a0e28432b82b72b0e10067c41231ec6b6bc94580026,
                0x1040600215c94c1d8a96fd74c1060009c9d75071bbb31518]))
              (.leaf 7073 0x13fdea9f11eb91f866))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7074 (packHex 0 [
                0x200000,
                0x92bdd69056a05e3c52ae3ef31221604112b307020,
                0xd59e6d84337c84aac000166182000c561ed525f2e2513e]))
              (.leaf 7075 0x2a5053e6ef1e57dd8))
            (.node
              (.leaf 7076 (packHex 0 [
                0x2000000000000007aafb47,
                0x58405c7341de10303ac01607e3020024835fda3d3124e5f4]))
              (.leaf 7077 (packHex 0 [
                0x180000000000,
                0x11a9d84d9b325d3b8c1d90e0c3f84930327901c28000000,
                0x2b0b354b6cb13f670ae4581150049241820097b0,
                0x3a7e64f21d40aa00034f880c00707b0cef26e93db0300002,
                0x643080036704ddc4818f1c1ec08600024f6c7af64e0cb3f6]))))
          (.node
            (.node
              (.leaf 7078 0x3f73fabb673b1ae08)
              (.leaf 7079 0x373accc4fc3130b96))
            (.node
              (.leaf 7080 (packHex 0 [
                0xe0000000000a082,
                0xd3c90edf560ce49c61e5aa4e08058cc21f90180000000000,
                0x3437dbfc8bcb7d2bab02a52c3883e6026a821c28000000,
                0xfdc6b5c845a9b041ad9f80f2003a9018200461d,
                0xd042122294bd920002c588100153f0a38a59e5a147d00002,
                0x18306000ee4b7feff87fa2bb00870009179fbd4a40bf39fe]))
              (.leaf 7081 0x49a2906e2a3de97e5c))))
        (.node
          (.node
            (.node
              (.leaf 7082 (packHex 0 [
                0x10000000000002a43325416a1,
                0x92e60766d65b8ac0dea0cb00838200021d60c97c4a0e537a]))
              (.leaf 7083 (packHex 0 [
                0x20,
                0x1075a3c5e240677580003a818100165299271207e99b22])))
            (.node
              (.leaf 7084 (packHex 0 [
                0xe00000000004be7,
                0x69f14e833ea3e85fd009ce43067788e8b490180000000000,
                0x1acf898f259070a5f04781ec31833e01c6a11c28000000,
                0x229b33dc291d65801039780d0002d50142002104,
                0x52161f70e971c30002420810006d419ee19730dca9780001,
                0xcc308001786e5a531cfe3477c0870007a50359f1ef127614]))
              (.leaf 7085 (packHex 0 [
                0x3000000000007e022f3967908,
                0x3efc4375fb8a8d412b214bef2406000361cbeb627612d362]))))
          (.node
            (.node
              (.leaf 7086 0x2b01c952f404f76b8)
              (.leaf 7087 0x2f1eed947c0340f36))
            (.node
              (.leaf 7088 (packHex 0 [
                0x6000000000000056112f1fafe3e0e,
                0x7d22dd3216416180ae1e8e080043f33d020fec2a1b28000f,
                0x1c4040005268b12de47efaa240830005a26d1268f1278c9e]))
              (.leaf 7089 0x2425e780301ad2421a)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7090 (packHex 0 [
                0x10000000000008628b8068ba9,
                0x2e20761e1b1c8990be209c0ae38200022ea8db996ee14fa0]))
              (.leaf 7091 (packHex 0 [
                0x137aa7,
                0x576f973fb9dc47e0120003134281000593af655684fb49b8])))
            (.node
              (.leaf 7092 (packHex 0 [
                0xc000000000000040852a458e7d,
                0xa863e32077c1330089a40c08003481778464f2ab5f48000c,
                0xec404000a68c7ff047cba69d40830002164a8fd83b66db06]))
              (.leaf 7093 0x400038152a4ebed401046)))
          (.node
            (.node
              (.leaf 7094 0x3abe1bc91d5c8735a)
              (.leaf 7095 (packHex 0 [
                0x8000000000020fe603bbca0e358625,
                0x5861b2a3e45db078d06900c00000000000000769f126d65f,
                0x773940c7c4c08800239d8c08000fe4412779f1c949c80005,
                0x3c304000280dcc6fd1cf03f44084000422440673645f296a])))
            (.node
              (.leaf 7096 0x9b0be822bd568131ac)
              (.leaf 7097 (packHex 0 [
                0x800000000000cab0b1021811,
                0x16c18059538db1398166f5a4010005571a0cf2041ea20a])))))
        (.node
          (.node
            (.node
              (.leaf 7098 (packHex 0 [
                0x1c0000000000033ef1ef934018c59a0b4f59fc5,
                0x9075706ee8220300000000000000643508954ed03094a00f,
                0x5881fe00ca64182e3b04c69849bd7488fd5008a001715142,
                0x95ba4641481a5447d000150881000afa7160ab9d63c36,
                0x302080015f1eed1060b85a220087000299535b9424875c34]))
              (.leaf 7099 0x300766de18a6e0e5e))
            (.node
              (.leaf 7100 (packHex 0 [
                0x4000000000000000419a1c7f0df3507c2acc203d000ec,
                0xcc6020000f8294ed3003135b4102000339973256c6189a7e]))
              (.leaf 7101 (packHex 0 [
                0x1060c9,
                0xa46568464c0c85600ce001c5a2810005aad1e3a2892abda6]))))
          (.node
            (.node
              (.leaf 7102 0x4aab15f49f9508cc6)
              (.leaf 7103 (packHex 0 [
                0x800000000000012e59633870,
                0x6be7ae19efdd862065c037086381001d41a47b26961044a6])))
            (.node
              (.leaf 7104 (packHex 0 [
                0x180000000000000688afc168522,
                0x19bd1384e0c0d9804d880c10002bc42b276a5a175b380008,
                0xd0408002b6dce0b71384ca12c08700061a97a3d19728e7e6]))
              (.leaf 7105 (packHex 0 [
                0x20,
                0x6d5b37ad4d37fafadc00044a20100025a20f719488eba7e])))))))

/-- Kernel-checked Algorithm 1 certificate for `7042 ≤ b ≤ 7105`. -/
theorem certChunk_110_ok : ∃ node : CertNode, verifyNode node 7042 7105 = true :=
  ⟨certChunk_110, by decide⟩

private def certChunk_111 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7106 (packHex 0 [
                0x200000,
                0x21844a53b9163ac16aaa227e719422ec2504648020,
                0xc9f298267c50ba43000020c182000b03a72f72c6166644]))
              (.leaf 7107 (packHex 0 [
                0xa0000000000005d297bdc32cc8d61b,
                0x1848a0e1f423d01851a0e10000000000000000405f24d86c,
                0xaadac682afc0660015f50a0c000f288a3e6d465b23800009,
                0xe840600138395c8b4ce02fa1c10500410a2025687e601152])))
            (.node
              (.leaf 7108 0x1000ebc040f188f4e6ae2)
              (.leaf 7109 0x1000b26bdc947323253e0)))
          (.node
            (.node
              (.leaf 7110 (packHex 0 [
                0x200000,
                0x3172f1737a781b100241fe22b19c23fc26ef008020,
                0x1d261c7ff1a8ae739c00021a182000298be02431eb076e6]))
              (.leaf 7111 0xb92bbfc66d0bdc506))
            (.node
              (.leaf 7112 (packHex 0 [
                0x1c00000000000314cf08bf4a3b548f30e6897c4,
                0x304e9038cae1c30000000000000002e4b1c5094bbebd96be,
                0x6d816a007208182926017c3ccd1b9fd20920068000e4f142,
                0x255019291d20e5ff050000e586100040f7b3fa1078f7d0,
                0xb82080043252d75f4f08cc66c08700023da56ce2f1f602d2]))
              (.leaf 7113 0x24618ad68354f0e7a))))
        (.node
          (.node
            (.node
              (.leaf 7114 0x2a36b1140c15a33ea)
              (.leaf 7115 (packHex 0 [
                0x80000000000000b27375089b,
                0x40ef9fde8563858058602b7fc38100051eabecff0771a332])))
            (.node
              (.leaf 7116 0x10002bb6af495468ce8da)
              (.leaf 7117 (packHex 0 [
                0x60,
                0x6009cff081d888539400052e205002ee23dd3307cab37fc]))))
          (.node
            (.node
              (.leaf 7118 (packHex 0 [
                0x80000000000702b16f47c86f,
                0xde4d752f244b9181b90279d46401000db80c3f4679e48272]))
              (.leaf 7119 (packHex 0 [
                0xc000000000000001d7855cc6e4,
                0x5e2cc480acc09d002d160c08003861b2e341471bec100006,
                0x243040004e4d6abc820dafbac08300020e55d7a0063af502])))
            (.node
              (.leaf 7120 (packHex 0 [
                0x400000000000000106f7c978d191f3f83bbbe04d0015d,
                0x8c6020007b5904599144f01b010200b2bd59bf1f3c0c3d12]))
              (.leaf 7121 0x2be927e6fbf1c99b8)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7122 (packHex 0 [
                0x20,
                0xa89a5cf659ebaf4144000c44201000d5e3a2984011f8e52]))
              (.leaf 7123 0x5ea522e467e528f32))
            (.node
              (.leaf 7124 (packHex 0 [
                0x20ce82,
                0xf5ebde4941c4daa00fc0027a428300024fbacc1f418d7f1e]))
              (.leaf 7125 (packHex 0 [
                0x180000000000003cb525bbe46,
                0x20f54327f2d187207d204da903830002289ec7f649dfc168]))))
          (.node
            (.node
              (.leaf 7126 (packHex 0 [
                0x20,
                0x3d577efb2b06d9b78000494201001385f0826cd583439c]))
              (.leaf 7127 0x313ec65c06279c2be))
            (.node
              (.leaf 7128 (packHex 0 [
                0x400000000000000061396bed60bae3ca27cca04300114,
                0x706020009ff24053b0407e614102003543293790ec5e450e]))
              (.leaf 7129 0x62403b3262a89b85a))))
        (.node
          (.node
            (.node
              (.leaf 7130 (packHex 0 [
                0x5cd504f3292a4be7cb91403f000f9,
                0xd46020006f025f9afdc7d55941020006afb0c26f063bda7a]))
              (.leaf 7131 (packHex 0 [
                0x20,
                0x10df0842a2de9c3ceb8000f56201000803b06068fea2e70a])))
            (.node
              (.leaf 7132 0x297e0cf1c8b849574)
              (.leaf 7133 (packHex 0 [
                0x200000,
                0x14a83640ffd04c4e4ff661e90ce0da407ba447020,
                0x4295b7b716cfb60500000f018200034d12cf3972439e66]))))
          (.node
            (.node
              (.leaf 7134 (packHex 0 [
                0x10bb79,
                0x4a73c35ab7255aa0104002998281000c329e3667a634d95c]))
              (.leaf 7135 0x47144ede5e9546d3e0))
            (.node
              (.leaf 7136 (packHex 0 [
                0x40000000000000023bbf052fa770f5509954e06fc0289,
                0x8460200134f597aad0e1eee7410200027997a8faa741de34]))
              (.leaf 7137 (packHex 0 [
                0xa00000000000240c54089a625292d9,
                0x414596e2b83880340978e10000000000000001af71ac53c8,
                0x7fd1c6a4cc0930028590c0c00d7f49388de5b621ef0000f,
                0xa4406002596a146637675dfec1050011ce36a3c67fd166e4])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7138 0x2b121484cd410d2dc6)
              (.leaf 7139 (packHex 0 [
                0x179319,
                0x85c53c0f725ab1e01b4006218281000380a0c793fb4eac5c])))
            (.node
              (.leaf 7140 (packHex 0 [
                0x200000000001c1c8fa9c3625c23fb9657484246,
                0x708f209a34220380000000000008f4333dfa64070a7a1d9e,
                0xbb859059402c46438600000000000000012cf47d4726f64d,
                0x783df01bc0065b228501052de826a33c191cd400074c102,
                0x1bc181c32a2178c9db000086061001390ad59942f8586a,
                0xe82080015b536630c23867b44088000232882360d2c4ad8e]))
              (.leaf 7141 0x1000666e9f6b5b67bf8f6)))
          (.node
            (.node
              (.leaf 7142 0x428b742f6e3046160)
              (.leaf 7143 (packHex 0 [
                0x20,
                0x17f1bf762299518b900005442010003539634ac4ed20a0c])))
            (.node
              (.leaf 7144 (packHex 0 [
                0x800000000000ca6817e651eb,
                0x70fe7b98d7048cb119412b8e64010002c2c05f1b88229916]))
              (.leaf 7145 (packHex 0 [
                0x200000,
                0x5065c18085ff6a8ecf8795eb13a1888148e987020,
                0x2af5b04e093e8992d400018618200027803d180b1849f72])))))
        (.node
          (.node
            (.node
              (.leaf 7146 (packHex 0 [
                0x8000000000000ba094ad7110,
                0x3ea467d160f188f0ac0084086381000371b1833127804686]))
              (.leaf 7147 (packHex 0 [
                0x80000000000006282d84eb0d,
                0x874e3e2b13a5881094a06783038100026608436ef3c9466e])))
            (.node
              (.leaf 7148 (packHex 0 [
                0x40,
                0x207d76c452d1a08b6400051620300022d58a91333294b6e]))
              (.leaf 7149 0x100028db79b510f0e5386)))
          (.node
            (.node
              (.leaf 7150 (packHex 0 [
                0x20,
                0x2a3a5d1e33e11124a000099e2010004f29b5b6d3d6b0c8e]))
              (.leaf 7151 0x5f5d368fbc1273008))
            (.node
              (.leaf 7152 (packHex 0 [
                0x8000000000000f021f6c8d7f96c436,
                0xbbe49362c439d8361c00e0c00000000000000061819cad73,
                0x533e5e8de3c05f00137e0a0800107ba80a5a510ee8100003,
                0x80304000e89f27f3677328fbc084000261e7d41ef935406a]))
              (.leaf 7153 0x2ba4e4d9eecbff14c)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7154 (packHex 0 [
                0x200000,
                0x1e1a2dd9f8316c624545b2cbf1581c00199d9c7020,
                0xd95ce42556a59a9880001b418200079af1ba4d1effbee4]))
              (.leaf 7155 (packHex 0 [
                0x20,
                0x6e99a2c275d7287174000bca2010002a14763f049293a06])))
            (.node
              (.leaf 7156 0x2b1f4af2fabb32096)
              (.leaf 7157 (packHex 0 [
                0xc000000000000002049d21b9386415c8e0d2e048c013e,
                0x6c60800008d5f92d6ef84b8841080003793a306128647520]))))
          (.node
            (.node
              (.leaf 7158 (packHex 0 [
                0x156faa,
                0x64337ac4dad64260176004c2e2810002467edf6deb1f69fc]))
              (.leaf 7159 0x91f3e00513e26ae3a))
            (.node
              (.leaf 7160 (packHex 0 [
                0x80000000000095029a253678fe2ae6,
                0xd5ff48e3504ae853349100c000000000000000a3963dc4ac,
                0x49e2da1dbec073001aea0a0800177f741dd3a25142f80004,
                0x5830400173c6dc3e600b2d2c008400021e63de1598b54f6a]))
              (.leaf 7161 (packHex 0 [
                0x20,
                0x1e446899926ce66a140007322010007e6055c5881bb6890])))))
        (.node
          (.node
            (.node
              (.leaf 7162 0xbbb25a23f394afca8)
              (.leaf 7163 (packHex 0 [
                0x80000000000024b3824e05cdab1ec0,
                0x40559322d43bc039190900c000000000000000fbba18e091,
                0x7ca4a1bd8bc06100144b0a080036869e528e906e33080003,
                0x983040009967af5319ef53fd00840003753f38766d62234e])))
            (.node
              (.leaf 7164 (packHex 0 [
                0x1000000000005082dad0729a5,
                0x64a7e265fdf290b19c4236a9a40200041300e1333335984e]))
              (.leaf 7165 0x10025b9e96b4748ef49b2)))
          (.node
            (.node
              (.leaf 7166 0x222c31806c36abe33e)
              (.leaf 7167 (packHex 0 [
                0x20,
                0x1281e2665c2d931db34000e8a20100056c272a037ac418bc])))
            (.node
              (.leaf 7168 (packHex 0 [
                0x10000000000000d,
                0x5c638d5fdfac6d62707830e2502d4823f728e1a08b5f0a12,
                0xc29aa67feb804f000e590a140121f35ec761a78c9d300002,
                0xdc30a0042c80bed484f2645e408800025458f142031ed22a]))
              (.leaf 7169 0x216cedf9c916ba354))))))

/-- Kernel-checked Algorithm 1 certificate for `7106 ≤ b ≤ 7169`. -/
theorem certChunk_111_ok : ∃ node : CertNode, verifyNode node 7106 7169 = true :=
  ⟨certChunk_111, by decide⟩

end Papers.arxiv_2406_06191

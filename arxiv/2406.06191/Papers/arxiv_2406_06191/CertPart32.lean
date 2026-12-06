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
# Algorithm 1 Kernel-Checked Certificate Part 32 (`7810 ≤ b ≤ 8129`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`7810 ≤ b ≤ 8129`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_122 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7810 (packHex 0 [
                0x131478,
                0xd92319819004dde0174004bb828100088ab513395125a886]))
              (.leaf 7811 (packHex 0 [
                0x1000000000000000135e5d,
                0x2c6def29deae7af01e80076ba28100048311049284f8f2fa])))
            (.node
              (.leaf 7812 (packHex 0 [
                0x30000000000079cb3706d2a6a849911b6,
                0xdd271d62b2434abf080416653d96ddf4130d537401cc0044,
                0x505020175bc110ede141d90ac1030004c8f537ff17af00ce]))
              (.leaf 7813 0x200026e37f0614f57495e)))
          (.node
            (.node
              (.leaf 7814 0x4553a5d4e26c3d786)
              (.leaf 7815 (packHex 0 [
                0x40000000000000036ac0aecec34619f61dce206680232,
                0x5060204615af54fac22dacbb810200037bcf46b071e073b6])))
            (.node
              (.leaf 7816 (packHex 0 [
                0x3000000000010d37c3b26e065c8bcd960,
                0x51b120030a040474c804191c3beb84dc3348c59401f4004e,
                0x4502000e26e7656a8b5e16941030005c10ba1fb5128ad76]))
              (.leaf 7817 (packHex 0 [
                0x86b69a695eb56d4ad5e5402f4009b,
                0x1050600073a5e19d4903d6ffc105000676007ab39288a9a4])))))
        (.node
          (.node
            (.node
              (.leaf 7818 (packHex 0 [
                0x20,
                0x754dc4a97ba8fd84e40005162010009fe886e5a154cd032]))
              (.leaf 7819 0x2c497c16e04e529c6))
            (.node
              (.leaf 7820 (packHex 0 [
                0x800000000000000037cf971d1a556e086b146033c00b4,
                0x8c506000b023bfecdc87d5564105000478be3e316b48569c]))
              (.leaf 7821 0x200420096c6e902079192)))
          (.node
            (.node
              (.leaf 7822 (packHex 0 [
                0x1000000000000006243504,
                0x809abf1915d9c01047201e5563010003b6ce35c8d736a65e]))
              (.leaf 7823 0x93978327806fc7b65a))
            (.node
              (.leaf 7824 (packHex 0 [
                0x200000,
                0x42d1a9d42775290a0f9bcc551aa25a82a00448020,
                0xf5b5410635198dfc800022a1820003a2e8c934f182d45e]))
              (.leaf 7825 (packHex 0 [
                0x20000000000000059a328c,
                0xa69e52e4d6a0adf03aa015f5c302000227dabc464bb7f86e]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7826 (packHex 0 [
                0x20,
                0x2a78dacbc32a9c43c40003e0181000455ea8148e746dc10]))
              (.leaf 7827 (packHex 0 [
                0x100000000000000024d39e,
                0xc5b00661039e4a7023c009a103010005a4ea75696f1e1df4])))
            (.node
              (.leaf 7828 (packHex 0 [
                0x200000,
                0x5177f193050186c23c569ef0b80b9c05e9207020,
                0x421a93785d9771c0ec0000d0182000abba245c622071130]))
              (.leaf 7829 0x1000219f63668e914a8da)))
          (.node
            (.node
              (.leaf 7830 (packHex 0 [
                0x600000000000005d261648c36b935,
                0x284f29561e42228167fd8e0805917911d687f99e03880018,
                0x68402000edd8c98622ff257280830002e0925525a384c4ea]))
              (.leaf 7831 0x2193b2ed72f618ea2))
            (.node
              (.leaf 7832 (packHex 0 [
                0x2000000000004467f35442584a8676be72b86c6,
                0xb898b0abc6d203800000000000020a395ce9995a1b79efc8,
                0x9885d05e603090c38600000000000000027d695f081ee7c1,
                0x1eb23b01d2006dd828501b7054ba764e9589b380007c3102,
                0x38c4b40ee2305756ef00008c06100135e078bdaaf5c05c,
                0x58208001a8a1390bfa30d74b40880002b719e2ac2d7b754e]))
              (.leaf 7833 (packHex 0 [
                0x80000000000003,
                0x6fd22cb3c98cabe16a500361cc1fb013da10e0c36a117bf7,
                0x24f32cd18c003c0009270a080006f6e5d9a6d098c7d80002,
                0x1c304000d84489a4a9bb1183c084000482d949d15c575c98])))))
        (.node
          (.node
            (.node
              (.leaf 7834 0x7dd17d528213204ce)
              (.leaf 7835 0x8d648bf5d22ae20fc))
            (.node
              (.leaf 7836 0x10002834a4ce7aa3151b8)
              (.leaf 7837 0x4002dc8678e5db2788b98)))
          (.node
            (.node
              (.leaf 7838 (packHex 0 [
                0x800000000000006120dc4547,
                0xe61c36fae2b186106400357683810004d0abacd09fd4101e]))
              (.leaf 7839 (packHex 0 [
                0x20,
                0x7958aeab90702c4ac0002f81810003e5ed425610ef5272])))
            (.node
              (.leaf 7840 (packHex 0 [
                0x60000000000006e7d9cd32439a790,
                0x30df8ea21827581c7978e080363dc694c6a130ff098001c,
                0x8c4020012f52737e5b4c25708083000254435ef44e4852e0]))
              (.leaf 7841 0x28c895bc16786a6aa))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7842 (packHex 0 [
                0x108b86,
                0x41a3844d7b5441400d8001e7028100021cfc6a760402a33a]))
              (.leaf 7843 (packHex 0 [
                0x20,
                0x514d1e77e1c82c2b80003de18100097c9517839befe9b4])))
            (.node
              (.leaf 7844 (packHex 0 [
                0x200000,
                0x43e9500b9cdd3f1b356f43e5f18420f02194548020,
                0x290fe0511d4d3c245c0001f0182000285e9b00f14cc9866]))
              (.leaf 7845 (packHex 0 [
                0xc000000000000009b019521296,
                0x5e149e15d940c800435f0c08039dff3e33bea5e387c00007,
                0xfc404005f85635c80c0ccfcf40830002db53accfdf6618f4]))))
          (.node
            (.node
              (.leaf 7846 0x230f6dc72da701942)
              (.leaf 7847 (packHex 0 [
                0xc00000000000680,
                0x9d7f5cb61b1cedbcd1efda2ec3eb83de2b10140000000000,
                0x98df4e96f105ab5b76aa040d8804d010c100d4311429,
                0x84ec1e58f3002e8005fd0a0c0096a2a9abd50dd06bd00003,
                0xb8306002f911d59061817f5cc1060002ab8c52bfe184c286])))
            (.node
              (.leaf 7848 (packHex 0 [
                0x20,
                0x28b8083ab58195187400037e18100040d275d3efcdf2292]))
              (.leaf 7849 0x317e7ab5d3d7d807e))))
        (.node
          (.node
            (.node
              (.leaf 7850 (packHex 0 [
                0x180000000000001269c3f466ae3,
                0x4fabde594b415f00abf50c10005e644d19337000e858000e,
                0xe8408004afd38f8e16f19a33c0870004568247d67b7f5f24]))
              (.leaf 7851 (packHex 0 [
                0x10000000000000007feb08,
                0x3af904a33839e4b01d6006f2e281000b39dcdc5a89b4b7be])))
            (.node
              (.leaf 7852 0x1000238af01072f4f9372)
              (.leaf 7853 0x20004f185ad22dca302c2)))
          (.node
            (.node
              (.leaf 7854 (packHex 0 [
                0x60000000000002b1dae5925eea41f,
                0x33482c6a1a01b880fb080e0805ad2d0209488944f1e80013,
                0x3040400d0d25c24e2044dbfcc08300036bc2d3d0aed88f10]))
              (.leaf 7855 0x14ba2980a28ee26f14))
            (.node
              (.leaf 7856 0x26cf8bc1db37a1ddc)
              (.leaf 7857 0x2aa56d4c5a1875ae0)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7858 (packHex 0 [
                0x400000,
                0x1849d0586bf1c5c2c2c38ee2715a1c3c19f9c87040,
                0x1d86b4147da6a497d00001b4184001527d3ff7812e30c86]))
              (.leaf 7859 (packHex 0 [
                0x1a2eb0,
                0x24d333f9629de3e01640046002810002982d34e2a9b12402])))
            (.node
              (.leaf 7860 (packHex 0 [
                0x60000000000001a222dbef94a2095,
                0x4f70f22e2342a60203298e0805115cd1a313b8da9e58001e,
                0xfc4020007353a95d6cd5baccc0830002cdd9c33b73be2f38]))
              (.leaf 7861 (packHex 0 [
                0x80000000000002,
                0x126e1950484da58cf6efd3e1c41ee012fe50e0c57bef8143,
                0xcc8ab802a0803b0008da8a08003cf77952e9ab926b380002,
                0x1030400023a56cae1038bc6840840002f73b02b34efe2c6e]))))
          (.node
            (.node
              (.leaf 7862 (packHex 0 [
                0x8000000000016d9ae6cdeaa9d45d22,
                0x52b059e39c541864f04100c000000000000000b20f4587b3,
                0x10df640de7c07d801efd8c080046541780f2cc9076100004,
                0xc03040003bdc5c798debae09c08400047e8f0e53932fdd2c]))
              (.leaf 7863 0x2888e469b5123820a))
            (.node
              (.leaf 7864 0x339747dfd965ec720)
              (.leaf 7865 (packHex 0 [
                0x139566,
                0x9b32e3bacf37430013e003a4c2810004d56ac74d3033aa96])))))
        (.node
          (.node
            (.node
              (.leaf 7866 (packHex 0 [
                0xa000000000002b18fd9806d7dc0dce,
                0xbdb38962642f7026e4d0e100000000000000011d36ed8fc6,
                0x5a4f1c5df6c07f801fdc8c0c005a0a93d837afad9518000d,
                0xc40400021c3c3d0a9126ec1410500022ce01b89599fc732]))
              (.leaf 7867 0x409297a771877e64a))
            (.node
              (.leaf 7868 (packHex 0 [
                0x8000000000000000262c51ab4e41570ada8be02ec0098,
                0x45060049aba60a08843fa7f01050005142033e7de31bc42]))
              (.leaf 7869 (packHex 0 [
                0x20,
                0x1027f32d72344a90a00003921810005d201fdd7a5304d00]))))
          (.node
            (.node
              (.leaf 7870 (packHex 0 [
                0x20,
                0x27303aea85434bed49c001254201000364fa763d887bd43e]))
              (.leaf 7871 (packHex 0 [
                0x600000000000030a4a7762bf1b947,
                0xe40983e204253819f3e0e0807b53e9f036398aeb788001a,
                0xd4402000de749c1a7e0f26a04083000275d8085466231aca])))
            (.node
              (.leaf 7872 (packHex 0 [
                0x400000,
                0xb3d34bf03060fcf2b9973a7711815080fe7e07040,
                0x601e18d33f9c068c7c00015418400046b255e22c1be56ca]))
              (.leaf 7873 (packHex 0 [
                0x800,
                0x5b7f6daf0c1725be6718a860a4404d1a86040,
                0x1771bfbbe377956dec0000bc184000272c547bcf1566dfa])))))))

/-- Kernel-checked Algorithm 1 certificate for `7810 ≤ b ≤ 7873`. -/
theorem certChunk_122_ok : ∃ node : CertNode, verifyNode node 7810 7873 = true :=
  ⟨certChunk_122, by decide⟩

private def certChunk_123 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7874 (packHex 0 [
                0x200000,
                0x7dc49a03fc7cbca24a6a26f0e40fb009c3647020,
                0x1c126b4f331e1e8ec00010a1820002dd5bd1bd6b361822]))
              (.leaf 7875 (packHex 0 [
                0x20,
                0x366448180382e15b40003621810002e282789e7cb006ec])))
            (.node
              (.leaf 7876 0xc8ceccdb2a96f9594)
              (.leaf 7877 (packHex 0 [
                0x1000000000001cdfb076663a0,
                0xa189e8f9ed728dd13cc16d11a40200037151dc9ede21029e]))))
          (.node
            (.node
              (.leaf 7878 (packHex 0 [
                0xc00000000000000a1366b5e7fd,
                0x2772075bf0c0d4004a620c080af32f12b0768a55c7680008,
                0x844040013b06bfaa07a5db99c0830004232ccac65d97f2b0]))
              (.leaf 7879 0x782024b039e12297a))
            (.node
              (.leaf 7880 (packHex 0 [
                0xc0000000000001c0f256112b45e6b,
                0x26290a361bc1e18123890e100475f4684a27631ada580015,
                0x3040600059bfd4101d0781c540870043d0f04d2b97e3b5e2]))
              (.leaf 7881 (packHex 0 [
                0xa00000000000147189ea4ab45756d7,
                0xb21ea7e2502d3823e6e0e10000000000000000e9a420c311,
                0x9e47ded092c07a801de20a0c007546cf9d6f972c53f8000c,
                0x70406012113c4f5df1a79dca810500021d2eedabee63054a])))))
        (.node
          (.node
            (.node
              (.leaf 7882 0x65968d7c67f13e228)
              (.leaf 7883 (packHex 0 [
                0x400000000000000d9f6767dc9041e0cb6ab76078402dc,
                0x906020009cd617ab5e9252d18102000e33c15f4604daeac2])))
            (.node
              (.leaf 7884 (packHex 0 [
                0x40,
                0x3969b63f84c65ce146800132c2030006f3e1cb1f31ac17e2]))
              (.leaf 7885 (packHex 0 [
                0x40000000000000013ac7db81753a6dce8a09204fc0172,
                0x3c602000ec4c51f41c74d66541020005b014403c6f27807e]))))
          (.node
            (.node
              (.leaf 7886 0x2ec4d7aa768c7122a)
              (.leaf 7887 (packHex 0 [
                0x3000000000002d4cb223edc59ffa6db12,
                0x54cf1721eec1e3cb4704144b8546d4e8f511e5e40170002f,
                0x28502002ff394547abe08c82c103000274f8dbc9174f40ac])))
            (.node
              (.leaf 7888 (packHex 0 [
                0x20,
                0x2762cc04943f8cc6ec000ac82010003ebff8ac7e28d016e]))
              (.leaf 7889 0x30ce07eec32378ba2)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7890 (packHex 0 [
                0x100000000000000021d43b,
                0xbbab03daac6ef730204008242301000207c68796dcb85a06]))
              (.leaf 7891 (packHex 0 [
                0x8000000000002b,
                0xe28fc87c4ad970deef87ace2bc3930351090e0ecdcf452c2,
                0xf16ee19fe9805e0013218a08000950d66f2fefe92a200003,
                0x70304000cbdc3da6579581d100840008a90b2f02101d5b0c])))
            (.node
              (.leaf 7892 (packHex 0 [
                0x400000,
                0x6f818b4aef02963db6ef1101d320c324c43ff188040,
                0x1485122bbcac1c17340002c21840028f55558c2ee379362]))
              (.leaf 7893 (packHex 0 [
                0x20,
                0x2697e97f6f9ed34310000562201000412b789d423c66928]))))
          (.node
            (.node
              (.leaf 7894 0x2a67972ec19c95ddc)
              (.leaf 7895 (packHex 0 [
                0x200000,
                0xdd5085375e601c6d72643092d1f62f383d35f48020,
                0x239499b62512245a9800029e1820003cc90cc7794d0dbba])))
            (.node
              (.leaf 7896 (packHex 0 [
                0x6000000000000e02c43175f6bfcba,
                0x570f24f225c2e8825a5d8e080424eab8927dd118aed80022,
                0x604020008d43120281a3f63180830002e74bcdd3a38c5500]))
              (.leaf 7897 0x10005fc6963f897df2496))))
        (.node
          (.node
            (.node
              (.leaf 7898 (packHex 0 [
                0x200000,
                0x4a7516a71974b1e1470ef1d4319222a02482c08020,
                0x117aa1ed595ae77e600002041820002a3cbb7eb444d6494]))
              (.leaf 7899 (packHex 0 [
                0x1000000000000004dffb0d,
                0x5690e7686964ac9040e01a0e83010006aaabd0e2454afe34])))
            (.node
              (.leaf 7900 (packHex 0 [
                0x100000000000,
                0x161488d9591b77b97ab86d8c15680a5150c0c0a57e152b,
                0x4ed41ca66c002c8005998a08003f4de6e7545781dc080001,
                0x84304000b6104f9d1a5e4b0ac08400020c0ad191ef31774e]))
              (.leaf 7901 0x1000205a95952b023e06c)))
          (.node
            (.node
              (.leaf 7902 (packHex 0 [
                0x11cbc5,
                0x5c6851fc0bbc2780148003d822810033b96377689a2870be]))
              (.leaf 7903 (packHex 0 [
                0x104814,
                0xc55f568918077aa00d4001de4281000ebc1ec9a4d9f2fb12])))
            (.node
              (.leaf 7904 (packHex 0 [
                0x400000,
                0xfc940dc5bea0306e24f0d3a8f1d62b1c3499bc8040,
                0x1276f2f3ff5ef3ad5400026c184000327cd02dd58e1908e]))
              (.leaf 7905 (packHex 0 [
                0x20,
                0x3ecff3173e2cac4c840006de201000e92bf0ff9c0ff0f48])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7906 0x22d6a24f5532f1b06)
              (.leaf 7907 0x2b4034cb53d1d05c6))
            (.node
              (.leaf 7908 (packHex 0 [
                0x13a11e,
                0x1fc51d30bfcfd80015c00439228100026901cc019558676e]))
              (.leaf 7909 0x72df09b4cbcfad686)))
          (.node
            (.node
              (.leaf 7910 (packHex 0 [
                0x4000000000000001d97c018bf91cafa93bc8e0640021b,
                0x4602001af4a616ff0e76b418102000dfa027692dac56e4e]))
              (.leaf 7911 (packHex 0 [
                0x4000000000000004b8020a7ba8bb634fa3cbe06d80273,
                0x206020008a57d059d8233d3a4102000696d0941a62c01a9a])))
            (.node
              (.leaf 7912 (packHex 0 [
                0x112c00,
                0x5a24ecede47a368010a002b642810005fbe44087285ddb4a]))
              (.leaf 7913 0x100053d86a0814ab3765e))))
        (.node
          (.node
            (.node
              (.leaf 7914 0x7d180a73a469d28d4)
              (.leaf 7915 0x49682ce907ee67e28))
            (.node
              (.leaf 7916 0x100056cf2df91463d993e)
              (.leaf 7917 (packHex 0 [
                0x24000000000000065c2e363f7cc,
                0xade4a0dd28c148809a268c18021fa5bd374cc7a97778000d,
                0xd840c00579a5aa19d4acd817c08a0002a3d5ed1877425b8e]))))
          (.node
            (.node
              (.leaf 7918 0x43640694aa905dada)
              (.leaf 7919 (packHex 0 [
                0x140000,
                0x436cb211a4e1f16772266225dc838c9b1112a02020,
                0x24458d22c6af35c9feff4981d200ae07181,
                0x80620f1d8be39668c209000376880800500cd87381ce0574,
                0x802040011122c07c1a0be2d2c08500067f38754df8b8df14])))
            (.node
              (.leaf 7920 (packHex 0 [
                0x24000000000065d345465521,
                0x36003126ebcf2c6708f109a2f42040000000000000a3acfa,
                0x1d0dbd2b53d5ac52d8620658036d1c387000000000000002,
                0x51c2c59bddbcf7cbe77430240009bec30627658b17a18bf1,
                0xabdb6e00cc001bb82850013326ccf9c085b7f2e000276102,
                0x80019a8ffb5435270ae600003806140022eee25eceb46494,
                0x4820a003bdf0b9d092a6856fc0890002f4f1446887b5f7ea]))
              (.leaf 7921 0)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7922 (packHex 0 [
                0x100000000000001,
                0x69d43a6f515a951c100af2618819600db4e0e18677f7c51f,
                0xe424a587fc80330006ee0a1400aa2d29449cb1077f180001,
                0xc030a000bdae8679a791bdf0c089000847a00eaac461414e]))
              (.leaf 7923 (packHex 0 [
                0xa00000000001e6fad86eb8b36e71b4,
                0x9e755f641c64e088a0c10100000000000000278c819928ac,
                0x43aee9f27740e90057098c0c06231bd168128b7e7398001b,
                0xb8404002795a35cc3e505981c1050002af6d9ec69933354a])))
            (.node
              (.leaf 7924 0x1823c77d8c69a2dc36)
              (.leaf 7925 (packHex 0 [
                0xc0,
                0x60da83b05e18f10c080006ee20b0003e1215a25f62c7002]))))
          (.node
            (.node
              (.leaf 7926 (packHex 0 [
                0x10ce02,
                0x91cb196f9762ff200f800268e2810036a0629c303d5cad28]))
              (.leaf 7927 0x51a4353156621cd0a))
            (.node
              (.leaf 7928 (packHex 0 [
                0x20,
                0x3d78a10c0b10e5480400086020100036febfe4ce59bc06a]))
              (.leaf 7929 0x1408e97e36afe0c8f6))))
        (.node
          (.node
            (.node
              (.leaf 7930 (packHex 0 [
                0x260525,
                0xa76b0b6a2bf7e1e014e003ef4282000386d6151daf0e5bd2]))
              (.leaf 7931 (packHex 0 [
                0x200000,
                0x7bcaeb894d4c281857c46b0c00c500684147020,
                0x11dd5803e2a1e75bd40000da18200128edbf7c3837f0334])))
            (.node
              (.leaf 7932 (packHex 0 [
                0x400,
                0x485f3090a039ae025665be60b08056f906020,
                0x3d02cfa5ba78e543c0000c6182000386d9dddca1f44bc4]))
              (.leaf 7933 0x1008df620beb2b9fbe3ca)))
          (.node
            (.node
              (.leaf 7934 0x2c499cae4dbbdb0da)
              (.leaf 7935 (packHex 0 [
                0x20,
                0x6052c7c323ea5172800035c181000272363ba9df973480])))
            (.node
              (.leaf 7936 (packHex 0 [
                0x30000000000046f57fefcf29aac00e633,
                0x6d3b1fc301c3f260880437df62c02b43af7776d401f0004d,
                0x85020004b41ed1331b602ca41030004159dbe29ab4b8316]))
              (.leaf 7937 0x10003a7b9fef622b3f0ba))))))

/-- Kernel-checked Algorithm 1 certificate for `7874 ≤ b ≤ 7937`. -/
theorem certChunk_123_ok : ∃ node : CertNode, verifyNode node 7874 7937 = true :=
  ⟨certChunk_123, by decide⟩

private def certChunk_124 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7938 (packHex 0 [
                0x80000000000002,
                0xd00fdba14c766b3f24607ba1b81e181232d8e0c34dc091b5,
                0x620637d8f8803a0008920a08002c3dd3c8dae3f3bc380002,
                0x43040013e704b2b77a5ca48408400367c99a408b773dea2]))
              (.leaf 7939 0x281b13e7e806188f0))
            (.node
              (.leaf 7940 (packHex 0 [
                0x10000000000001c618c104122,
                0xfe276a77518388f0ad20857583820007a6b1c11f56cef37e]))
              (.leaf 7941 0x1000d62bd8d371d4eeab2)))
          (.node
            (.node
              (.leaf 7942 (packHex 0 [
                0x20,
                0x2c8447c8e4b8859d46c00128420100ec748a5b7d0ce80e52]))
              (.leaf 7943 (packHex 0 [
                0x10a73e,
                0xc04bc3da0bd1fc600f20024e42810003b9714ec6fe1566be])))
            (.node
              (.leaf 7944 (packHex 0 [
                0x200000,
                0xe6f72b1e4519ce525f8f4257b1f42ef03c9a088020,
                0x68800f9bb88d65cdc00029a182000633bcbac413f4067a]))
              (.leaf 7945 0x4df1fbcd6384ed276))))
        (.node
          (.node
            (.node
              (.leaf 7946 0x10004a652d5930a7d58cc)
              (.leaf 7947 0x2a93f31e7507f2d0a))
            (.node
              (.leaf 7948 (packHex 0 [
                0x201a95,
                0xd0286c62f7f32000b6001738283000221d1f48bd076e50a]))
              (.leaf 7949 0x100027e5dd18d5879217c)))
          (.node
            (.node
              (.leaf 7950 (packHex 0 [
                0x300000000000f3d429d09b5b8d3f311d3,
                0x1bc920831d442f14480428d61b72c4dfb661d9a801fc0050,
                0x14502000153cfd9534850091c10300099620b149e7a1ea46]))
              (.leaf 7951 0x2c7af203699d125aa))
            (.node
              (.leaf 7952 (packHex 0 [
                0x6000000000000a575d3596e944234,
                0x403ee5b62382ae020d6d8e0804f193e7bbf214bc9988001f,
                0x604020003903aef19bcf00bec08300027fef2a222722d4ca]))
              (.leaf 7953 (packHex 0 [
                0x80000000000356c5a0096508,
                0xcc8848d955df8ee16041b3ebc4010004b6e78940a23712ea]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7954 (packHex 0 [
                0x30000000000286b776933be4d6e626d4e,
                0xa1fb230371c4f3678805a5c8bb4644eda4cb680402200059,
                0x945020004d8185090ba8e8268103004815ce52e34998a2aa]))
              (.leaf 7955 (packHex 0 [
                0x4000000000000000200faa578304f64f10fe2031800a7,
                0x705020026d611d2ad558264401020003a3d66749d157765a])))
            (.node
              (.leaf 7956 (packHex 0 [
                0x30000000000ac65561efc1e33d7d898fd,
                0x707522635a84bbd50804334c0a14596ec68a5ea002140056,
                0xf0502002e9c324eb59d8f23b410300242754bc47de5bcf78]))
              (.leaf 7957 (packHex 0 [
                0x60,
                0x452cf5f77cb5c5d15c0007b82050013994f6020545bef8a]))))
          (.node
            (.node
              (.leaf 7958 (packHex 0 [
                0x20,
                0x15d5343e16a3e0f38c0003f61810014eb8b48b6fa94f94c]))
              (.leaf 7959 (packHex 0 [
                0x103821,
                0x161084a53643d3600d2001d2e28100029edbe2e8cad5c83c])))
            (.node
              (.leaf 7960 (packHex 0 [
                0x10000000000000072d63c2,
                0xdbe23fdb9ada2b303ba01695a3010015813e3ccec421aca0]))
              (.leaf 7961 0x258d0f50659f0275a))))
        (.node
          (.node
            (.node
              (.leaf 7962 (packHex 0 [
                0x10000000000000001c14a3,
                0xc226baec52c0f3701ea0077002810002df7d856622df429c]))
              (.leaf 7963 0x773b88d12addb681a))
            (.node
              (.leaf 7964 (packHex 0 [
                0x400000000000000d87a3295847251ba78c4e206880244,
                0x60602007711fde1ae3b34818810200048d2c00159f4895d4]))
              (.leaf 7965 (packHex 0 [
                0x45c9541d35e5bb372aa9c02400063,
                0x450200408126787f918b1798102000233a153a2b86876b4]))))
          (.node
            (.node
              (.leaf 7966 (packHex 0 [
                0x80000000000038,
                0xd22c3b084ee351de4adfdfa27831602989e8e0f821fc6034,
                0x15a984b3748054000fea0a080015f4e8188fed8662d00003,
                0xc304000372d57f5075ef7a2408400874068b93f70fd1d66]))
              (.leaf 7967 (packHex 0 [
                0x47d77f7f1dc444b0ea5f40260006b,
                0xcc502000d7f367971accdb2e4102000227d3948c9fdfe9b8])))
            (.node
              (.leaf 7968 (packHex 0 [
                0xc0000000000000330e2a4e801c,
                0xd07f8898acc0db004e910c080046d58ee9daf76624e00008,
                0xd4404001eda81205346993d1008300548e717531350c1410]))
              (.leaf 7969 0x22247bbe63433187a))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 7970 (packHex 0 [
                0x100000000000015026968f9bb,
                0xd9c8b035359f87207d204dae438200061720ca4f8c66154a]))
              (.leaf 7971 0x24c44415413242834))
            (.node
              (.leaf 7972 0x5853272811347be82)
              (.leaf 7973 (packHex 0 [
                0xa0000000000000,
                0xcbfafba933b33bdd54d591a19c1b400f7160e113b3847dce,
                0x2902b193f58051800f360a0c0064f847571aa6d611f80007,
                0x7c306003ebe09c5e6e73a13fc105000936f2c5643be40672]))))
          (.node
            (.node
              (.leaf 7974 0x72007ee756729656c)
              (.leaf 7975 (packHex 0 [
                0x183c53,
                0x6322432d566cfbe0176004c4e28100096d46d807290c6fba])))
            (.node
              (.leaf 7976 (packHex 0 [
                0x20000000000000016cd0f0,
                0xa6dbc7df1bd933b031a010a7e3020016d4db7ebd9a7afc14]))
              (.leaf 7977 0x23c5223e6916cec60))))
        (.node
          (.node
            (.node
              (.leaf 7978 0x2635c61b394aa6e0a)
              (.leaf 7979 (packHex 0 [
                0x800000000000014898149f04,
                0x446a3c669cac85c05d002f6683810009e9d3f16b81b4872e])))
            (.node
              (.leaf 7980 (packHex 0 [
                0x100000000000023044bdf0a80003b35,
                0x8db7b4e27030d028c310e180000000000000005b0a5f50a2,
                0x9f4752a120c053000fb08a100018688f71c65795d1a80003,
                0x430a006ecfe6709a2926fbfc088000327492c22695c5522]))
              (.leaf 7981 0x40e878518c2b00d080)))
          (.node
            (.node
              (.leaf 7982 (packHex 0 [
                0x104b43,
                0xe7e5b3ea9ab2b3800dc001f722810002a8d3dd3e76a39bd6]))
              (.leaf 7983 (packHex 0 [
                0x20,
                0x31fbdbc2d22f3e262400086020100025a61b719c473f328])))
            (.node
              (.leaf 7984 (packHex 0 [
                0x40000000000000017241c2154a7bcb624214204a00146,
                0x2c602000d7e0147c10a601ab410200040b32515298d7116e]))
              (.leaf 7985 0x10004ad1978f83f66da2a)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 7986 0x4f4220173222a80a6)
              (.leaf 7987 0x20efaf6b65b0a93e0))
            (.node
              (.leaf 7988 0x100038c35d8994b739a82)
              (.leaf 7989 (packHex 0 [
                0x800000000004e977b046a09e,
                0x9fb65d8e9fcf8ec15ba1aa6f24010002752122afa3d59a32]))))
          (.node
            (.node
              (.leaf 7990 (packHex 0 [
                0x20,
                0x730983d627c06d0c9600015422010003dede7ed41756ab16]))
              (.leaf 7991 0x5dd68ff0395f1e4c6))
            (.node
              (.leaf 7992 (packHex 0 [
                0x54c391debe566590e9f3402f4009b,
                0x2850200152a41d8caae8d2ef41020040137e7bdd7daf8eb2]))
              (.leaf 7993 0x14e44ef1d8cea77b24))))
        (.node
          (.node
            (.node
              (.leaf 7994 (packHex 0 [
                0x600000000000047c7270dd0710aad,
                0x72aa992a22428c01e2d90e0801da7f7ec82648db4b08001d,
                0xa44020011eae59b0afaf9b648083000fcbd6f1b8766b2be2]))
              (.leaf 7995 (packHex 0 [
                0x6000000000000197e5165c22553be,
                0x3671663e1c01eb012d078e0800f6220d0bde96d1f4180015,
                0xa040200038c07b4a0f98fe0740830003c49b8c07eef57f10])))
            (.node
              (.leaf 7996 0x46dcfa1b0fe185836)
              (.leaf 7997 (packHex 0 [
                0x300000000000c850b5db099ec0ebb05c0,
                0x37871ea2da839de6480412a5ac12e2b91815747401e00048,
                0xa4502000a3192684227e5e5941030009c5648968a094c178]))))
          (.node
            (.node
              (.leaf 7998 (packHex 0 [
                0x20,
                0x14f820650f94200a280003f218100027691d38826840f02]))
              (.leaf 7999 (packHex 0 [
                0x20,
                0x39c04148a4e4271dc74000f8620100027c920497f648879a])))
            (.node
              (.leaf 8000 (packHex 0 [
                0x40,
                0x1b659e48945293cd2d4000d36203000286fed460a39a2e1e]))
              (.leaf 8001 (packHex 0 [
                0x80000000000023be42863e72,
                0x428b50aa750b89c0c300a2ae03810002821d018fbd03fed2])))))))

/-- Kernel-checked Algorithm 1 certificate for `7938 ≤ b ≤ 8001`. -/
theorem certChunk_124_ok : ∃ node : CertNode, verifyNode node 7938 8001 = true :=
  ⟨certChunk_124, by decide⟩

private def certChunk_125 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8002 (packHex 0 [
                0x11e18e,
                0xc49179a6aefb5ee00c2001996281000364feee032c4041b2]))
              (.leaf 8003 (packHex 0 [
                0x11dc99,
                0x90f8a4bf620df9a0116002eba2810003d00bfaaec77cb9a6])))
            (.node
              (.leaf 8004 (packHex 0 [
                0x20,
                0xb659a28b3cf2ec2d40002f818100023e54f4fb2c2b67ca]))
              (.leaf 8005 (packHex 0 [
                0x30000000000000c9e4205ee0e,
                0xf40ebe8bae4988c0a7807e47e386001b2d53010af4e842c0]))))
          (.node
            (.node
              (.leaf 8006 0x29516b74c1711ecb4)
              (.leaf 8007 (packHex 0 [
                0x3000000000001d721eaf30bb4eeb8e797,
                0x30d31d22abc33d89c804227fc1274228b089f62c01cc0043,
                0x805020003a2ed0614d01124d010300ffa5b5b0e10185a7a6])))
            (.node
              (.leaf 8008 (packHex 0 [
                0x4af7c8208a0578c6e622802c8008b,
                0xd45020011b99b40e39219f89c10200021ee2ed9c07d9d952]))
              (.leaf 8009 0x439b577ceaa1478e2))))
        (.node
          (.node
            (.node
              (.leaf 8010 (packHex 0 [
                0x2000000000001b1602f72f21d9968afe7b4b146,
                0xd09b20b056f2038000000000003a2530394dc75bd346856f,
                0x5f85e05fa031ab438600000000000000019f9d976769c381,
                0xf86ca701d8006fea28500918442a5dcd06e32160007e1102,
                0x1e3fc50c2a8567c2a100008e0610004dc4499a16a86ea3,
                0x58208000dd617e33d61078f00088000480252a6df9b74830]))
              (.leaf 8011 0x11f3e6ab026950db8a))
            (.node
              (.leaf 8012 0x1000632d001de8f704eac)
              (.leaf 8013 0x20052706d023cecd1fa5e)))
          (.node
            (.node
              (.leaf 8014 0x310832e137d138628)
              (.leaf 8015 (packHex 0 [
                0x6000000000000019bed1eee788603,
                0x4994f4a616816900b4768e080066b61b7c73dc4b1f60000f,
                0x604040003c732d510fcf9048c0830017abdf284cad6662ca])))
            (.node
              (.leaf 8016 (packHex 0 [
                0x1022e2,
                0x59214d705927b1400be0018a428100020b1e70cb5e2b89f2]))
              (.leaf 8017 0x10004b0255becffa82c7a)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8018 (packHex 0 [
                0x20,
                0xe320002138b1a37f00002d6181000255055aa79467fdc4]))
              (.leaf 8019 (packHex 0 [
                0x20,
                0x1211e5dab7e5e07fbc0006ee2010004e07c9b9ba5c1026e])))
            (.node
              (.leaf 8020 (packHex 0 [
                0x4000000000000000580aae368522e0f1442960440011b,
                0x9860200129a459d65a39d5e64102002a3a9cabb490608152]))
              (.leaf 8021 (packHex 0 [
                0x3000000000007525f9518cbf3,
                0x8a15abeb149d8c310a61118de4060004fac9f8e1927b2a46]))))
          (.node
            (.node
              (.leaf 8022 (packHex 0 [
                0x20,
                0x33185c20b86e65980004582010003e651f2d25b85db46]))
              (.leaf 8023 (packHex 0 [
                0xc0000000000000eed23b7f5ffe,
                0x8d682cc6a4415e80ab9c0c0800466a85573350909c50000e,
                0xdc4040024d2241d859e3028040830002b1836a98af640298])))
            (.node
              (.leaf 8024 (packHex 0 [
                0x60000000000000efef90512bfacbf,
                0xe6b7e24e1b01d481168f0e0800a7bf741d3b2d5f44f80014,
                0x8840400672368b5525da230540830010c4cb48092f35c400]))
              (.leaf 8025 (packHex 0 [
                0x8000000000050775d6d636863d8456,
                0xe33fe6a43467f88fafb100c000000000000003710a1e2110,
                0x77f19535d1409300285a8c0800232636f292319923900005,
                0xa8304000626f304d57e32b0e408400156a7bef62c88c1b5e])))))
        (.node
          (.node
            (.node
              (.leaf 8026 0x22689179d670bd7e8)
              (.leaf 8027 (packHex 0 [
                0x200000,
                0x20bae3ee34be6481be52e42631781f981f59947020,
                0x1c18cb927a60cd4b680001de1820003e1278f03a66b4b3a])))
            (.node
              (.leaf 8028 (packHex 0 [
                0x100000000000b4e13666db358e94360,
                0x6f122164646f00a047d9018000000000000002cdcbe08128,
                0x1d66413bec09a802bcd0c140fa5da83f3a1a93d29600005,
                0xfc308000b340014ba4d9046240880006b0a921796b5d54ce]))
              (.leaf 8029 0x10002ea2bcabd355c5b44)))
          (.node
            (.node
              (.leaf 8030 (packHex 0 [
                0x4000000000000005f95b038db49b7ec04b79a06180205,
                0xe8602003bd9863a6efa490b24102000a3564e94d8b5203c8]))
              (.leaf 8031 0x6e3f1c3a30e25f2e2))
            (.node
              (.leaf 8032 (packHex 0 [
                0x10000000000007ee350c6c885,
                0x86352579deea8af0e4a0d4146382000eab2e665f439c9678]))
              (.leaf 8033 (packHex 0 [
                0x100000000000000fd34ee0,
                0x9db6fbc6f51f77f057602ab6830100032b2797715b90df3e])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8034 (packHex 0 [
                0x20,
                0x3d8e332be8f6875e4c0006ba2010015642f83d4f615bfde]))
              (.leaf 8035 0x8a8361dc40f8b573a))
            (.node
              (.leaf 8036 (packHex 0 [
                0x12fcf1,
                0x841f524d4b5f708013a00393c28100028be6cb057560778a]))
              (.leaf 8037 (packHex 0 [
                0x1800000000000a726abe3949c,
                0x83e513dd62298c81132120d164030004373cee485b9af3ae]))))
          (.node
            (.node
              (.leaf 8038 0x20e85da000b849280)
              (.leaf 8039 0x59a8d9d8fdc4cffce))
            (.node
              (.leaf 8040 (packHex 0 [
                0x1c000000000000bfe754f8205732351903affc4,
                0x6854904033f1c3000000000000002e962aa67984e2b2beb5,
                0x308180007e4d18284de8b6c082bffddd9c4006d000f87142,
                0x1c4f7d5a7ddbe3aceb0000f4061001b7b05426c1db4ca2,
                0x18208000325e0ba6af27c5904087000419ad6421a0d8be8e]))
              (.leaf 8041 0x15be1046aadb27f5fe))))
        (.node
          (.node
            (.node
              (.leaf 8042 (packHex 0 [
                0x100000000000c3c7db3bf3522,
                0x78c9403035b2909197c22c41240200030d4c659c17e01fde]))
              (.leaf 8043 (packHex 0 [
                0x200000,
                0x2734c19145de9a1b2c7fc8bf1301794133d147020,
                0x2a1f165f017aeebd800017618200032abffa5fb710a00e])))
            (.node
              (.leaf 8044 0x24b7b2fc765e542e6)
              (.leaf 8045 (packHex 0 [
                0x1800000000000397676194d96,
                0xeb022cdda4bd8ae0e3c0d2b3838300024678a04090dc81ee]))))
          (.node
            (.node
              (.leaf 8046 (packHex 0 [
                0x4000000000000007c07d08388bbe466f853b606d00270,
                0x186020001d739fae0676f9b9c102000693efbd2e8040deec]))
              (.leaf 8047 0x37b47e76d6f4941902))
            (.node
              (.leaf 8048 (packHex 0 [
                0x200000,
                0x1782c79ff249c45cf091d2970fc120c0c52747020,
                0xd078cc03cf359a7b400012c182000728d43eb03391961a]))
              (.leaf 8049 (packHex 0 [
                0x400000000000000044623ff1476d5c0d3b42a04100107,
                0xc86020006f173c70277c7e0841020010713532c91ab269f0]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8050 (packHex 0 [
                0x400000000000000bccfdbf18d48f1bb7591b6077c02d8,
                0x40602000e48929d21444970f41020002e1d17e6723e6386c]))
              (.leaf 8051 (packHex 0 [
                0x60000000000003a7a82333d77c5bd,
                0x643aebca20825c01a9000e08011615cf98a463a1e908001b,
                0x38402000cb495cb6176ae46580830005579915e20539b504])))
            (.node
              (.leaf 8052 (packHex 0 [
                0x400000000000000ab48594bcbe57e6eead44e07dc0316,
                0x6060200088ef69a9cd84294641020002ca00011ba082abc2]))
              (.leaf 8053 0x100032c0a20c19f33f7f8)))
          (.node
            (.node
              (.leaf 8054 0x29e06115660bd9b6e)
              (.leaf 8055 (packHex 0 [
                0x1c000000000011ab9a2d82b8094789a69b4e1c5,
                0xe07eb07ddc21c30000000000000091f2b8e2355aa56f4ccf,
                0x23822000e0e3182a89375b9014b85aad8eb009200191d142,
                0x5574d514b765a8095d00016688100013218189f5b21184,
                0xf820800336e5eb022edbef13c0870004a74f54b5cb8ac680])))
            (.node
              (.leaf 8056 (packHex 0 [
                0x80000000000063419b3f6ca2,
                0x4fd0aec734398b10e900daf8838100029ab80fc8def96af2]))
              (.leaf 8057 (packHex 0 [
                0x20,
                0x1856867b4b9570ef00000426201000ac54fce12855660c6])))))
        (.node
          (.node
            (.node
              (.leaf 8058 (packHex 0 [
                0x59a670ecf00a6087730b402b80087,
                0xc45020001ddb5df024e68cf84102000356226cdcc8014966]))
              (.leaf 8059 (packHex 0 [
                0x400000000000000052ba19eaa94fdb19309d603e000f4,
                0x38502000a6f939d23b0c4d4d4102000400cacd838b307a8a])))
            (.node
              (.leaf 8060 (packHex 0 [
                0x180000000000000a0b401d32f4d,
                0xfeea0479584139008e628c1000a5b72f7bd3b0b6e2d8000d,
                0x204080002d6045fa7b908adb4087001dbee0371bf01e287e]))
              (.leaf 8061 0xc3cb7c85da3b3c358)))
          (.node
            (.node
              (.leaf 8062 0x415d5d924ba93f21e)
              (.leaf 8063 (packHex 0 [
                0x20,
                0x1e59a3bd868caa56204000c982010002374fda8ca4e3b6ee])))
            (.node
              (.leaf 8064 (packHex 0 [
                0x1c0000000000346e4e3172677f2e24b1f00d4c760ad40,
                0xd413e2030000000000000422a06cfdf6daa6cc3c5ba582c7,
                0x15fb6182d94e42a2204b234a724700b600247414200163d,
                0x7e3aba1383d4780001e38810000f14daa1ff62c280600001,
                0x903080040d8194d5df195c9780870005aa362132d477ce86]))
              (.leaf 8065 0xd1bd4303bd165fb5a))))))

/-- Kernel-checked Algorithm 1 certificate for `8002 ≤ b ≤ 8065`. -/
theorem certChunk_125_ok : ∃ node : CertNode, verifyNode node 8002 8065 = true :=
  ⟨certChunk_125, by decide⟩

private def certChunk_126 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8066 0x1001213b150ac4be70fb8)
              (.leaf 8067 (packHex 0 [
                0x200000,
                0x5affbe601b780a4db158d070cc0d60077b0c7020,
                0x5db84459f8af9a5ac0000e8182000369bb23793b7769f6])))
            (.node
              (.leaf 8068 0xee3e1d738b8c2d03e)
              (.leaf 8069 (packHex 0 [
                0x300000000000499f2434c43c1,
                0x576c63f308d98de13f4171ede4060002625b5df8701200e8]))))
          (.node
            (.node
              (.leaf 8070 (packHex 0 [
                0xe0000000000a87d,
                0x485267424b8e9dacfd1c4e46c6fe0a262610180000000000,
                0x3317878c3804064b1381410c34037501fac81c28000000,
                0xc327a5c1bfac6d6f1f2680db00316c14200812c,
                0x69229552d860da00026908100042147193aaf9fc68100001,
                0xe0308001db6834b562b65faa80870003a3755901607fe212]))
              (.leaf 8071 0x28aadcc0f4869c1b6))
            (.node
              (.leaf 8072 (packHex 0 [
                0x4000000000000002a4b7d9f7c121975e124fe05440196,
                0xa460200144e118790e43fbc2410200026a183e0ec2aeef86]))
              (.leaf 8073 (packHex 0 [
                0x200000,
                0x1ed91e5e5076c7a2dea66eab70e40fb409c7647020,
                0x6ad48aa89f7d52779400010a18200060b47bebbdc2cc782])))))
        (.node
          (.node
            (.node
              (.leaf 8074 (packHex 0 [
                0x3000000000012f2df89fca85f1d21a799,
                0xae7921032b044e7ac8042b49da8857032984bfdc02000051,
                0x90502001cbe3c97341d3641ec10300024cb7838dae3a0b8a]))
              (.leaf 8075 (packHex 0 [
                0x80000000000007,
                0x5c4a76dc064cdf3667f64be1e8227816d120e0c2435580a4,
                0x8d9e2f00ea8040000a260a0800714e8c29d6ee4035d80002,
                0x403040000961038a81ca1b5340840014b2f6242eb65d800a])))
            (.node
              (.leaf 8076 (packHex 0 [
                0xc0000000000006e469183e44a289c,
                0x439196d61f8243018c2b0e10043ac0501afd9e4162680019,
                0xf8408002da06ef904617a05600860006990e835e457b954e]))
              (.leaf 8077 0x40003eb06431553cfabfa)))
          (.node
            (.node
              (.leaf 8078 (packHex 0 [
                0x20,
                0x3c4f61f343640de7980003ce18100140ef4d3365d21ba58]))
              (.leaf 8079 0x2750a0476b1a7376e))
            (.node
              (.leaf 8080 (packHex 0 [
                0x180000000000,
                0x418bf9d6ab132dc99f2735ecc4a05a204756f1c28000000,
                0x715d9cc78b2fbc11b7315814900613a18201e765,
                0x35b8ae139a5d63000424080c008e442b4a9b942749380002,
                0xd03060022883b9483b5ac9788086000242b6cd3fddf94fe6]))
              (.leaf 8081 0x5905ab3a62340dc34)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8082 (packHex 0 [
                0x180000000000,
                0x46c3e6e85dd96cc0cc728c5745106640581781c28000000,
                0xc62f891b5e5f1748b4c25816d0073e9182016ea2,
                0xb18173337873f50004c4080c0037f9171750c7b6f6680003,
                0x203060008ca9737a66f3f3858106001101aeb4a4bb35ac32]))
              (.leaf 8083 (packHex 0 [
                0xc00000000000000618801fbac5,
                0xb70a8b86d140ac8034ae0c080023556242cb810f95580006,
                0xc4304002c86c72ab00b9f02dc083000a51931e4dd43aa3d2])))
            (.node
              (.leaf 8084 (packHex 0 [
                0x8000000000001b97d778820290f2ed,
                0x2b9e1fe2cc3ae837c1d0e0c0000000000000021536ef5885,
                0xce590903bec0600013d58a08007948191a15260911c80003,
                0x843040016d5855fba835c63440840005687d5f6e3e134428]))
              (.leaf 8085 (packHex 0 [
                0xc0000000000055a,
                0xa1da7affff793aef63ee422f43fa83f72190140000000000,
                0x94755593dfab4d153cdf2c0db004e8e0c1011ec9ca5a,
                0x202ee9e61e802f0006140a0c00bc9e28ec8abb9619d80003,
                0xc030600cfef1b1cd4440c4e5c1060002fcabfdc80c9f8126]))))
          (.node
            (.node
              (.leaf 8086 0x4d3016b29d7ff5bde)
              (.leaf 8087 0x294facd310e5e1096))
            (.node
              (.leaf 8088 (packHex 0 [
                0xc00000000001642,
                0x18b80d129b1476f9bd9b8e3945338632a210140000000000,
                0x33a287c03b1f70787b9998c1120071f88c1046d557ad6,
                0x46e6ea38b2803800082f8a0c00b82bec53240943ebe00004,
                0xb43060012895592c8e69182c010600022a6b5a8977e4016a]))
              (.leaf 8089 0x2a32ca22f7726b3ca))))
        (.node
          (.node
            (.node
              (.leaf 8090 (packHex 0 [
                0xc000000000072a6,
                0x51b526b18df3999a90832e43067988ed3990140000000000,
                0x64a62912d6662e2b9026f5c149009a778c102bba88f7b,
                0xe4049c4bdb8041000a708a0c00131b2fffbf325758300005,
                0xa430600390ccf0648c397e6ac10600049afe86244fb2d86e]))
              (.leaf 8091 (packHex 0 [
                0xa0000000000000,
                0x58fca57bc1adc4974096f8216c16d80b8220e1075173a04d,
                0xb604d26db30047000c040a0c001a745699712a5e5ab00006,
                0x44306001e85f93208c23b673c10500031ee8318f6c65acd6])))
            (.node
              (.leaf 8092 (packHex 0 [
                0x600000000003541440bdd30da57d49d34,
                0xef4f28843b46f9b308088d27224c0915a863d7f002700070,
                0x7c50600054cd11fb7d47166b0106001bca706d342ad7f776]))
              (.leaf 8093 0x20002e401f29559bd459a)))
          (.node
            (.node
              (.leaf 8094 (packHex 0 [
                0xa0000000000002,
                0x6d67e55ada6f99706bd1f461e4224816a040e1194fd2a0cc,
                0x112beaf78e00620014a30a0c009f78a076142b4330480009,
                0x68406002146321932eb6cfa4010500039f26f8d094cba346]))
              (.leaf 8095 (packHex 0 [
                0xa00000000000081759b1dbd290b8de,
                0x175000222829281ea9a8e10000000000000002a0b7be0e7b,
                0xd203f2146fc071801a510a0c01e53d6332c8fc89f838000b,
                0x48406004d917262e70463b3bc1050022695cc328bae75b3e])))
            (.node
              (.leaf 8096 (packHex 0 [
                0x140000000000224738303fe59d5a042,
                0xf18e7de28833702c7ad8e20000000000000001a973ed9ccd,
                0x8f1d57084f40880023708c1800aded8e2ed6fa7799f8000e,
                0x1c40c001fb2777b438168a85410b0009ad4fabfd8b7ed292]))
              (.leaf 8097 (packHex 0 [
                0xa00000000000316f3ac70f8c502d78,
                0xc892c4631c449847d9c9010000000000000003d4b6f9db48,
                0x4757b1d742c0ab0034030c0c006c3e099b173b4b30180012,
                0xd040600ee5b30db4f633bedbc10500036ed5134766ba6a5e])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8098 (packHex 0 [
                0x140000,
                0x20f67168b0e6b73b066af024a04858cdd11a7a02020,
                0x38b085dec714078402f69981d900b2a0181,
                0x80f7e14f2143176b4bce000387880c0115a77b7e8557e136,
                0xc02040023901298fb414229040850002830e3de91074c052]))
              (.leaf 8099 (packHex 0 [
                0x2400000000001530b635d248,
                0xedfc29fc5d845c68091b09ed9120400000000000002dda12,
                0x13a1953fa007ddddf8630672038448387000000000000000,
                0x7701f0fd5d9679daaa8290248009f723060ef880be03f72e,
                0x839bbe00ce001c3c28501faf7bf687866501316000280102,
                0x801dc2aa7cd394bf18d00000388614003c8e7289309fef9c,
                0xe020a002364e9a5ad3d1e9274089000926084dc4e5e3b5c0])))
            (.node
              (.leaf 8100 0)
              (.leaf 8101 (packHex 0 [
                0x100000000000002,
                0x885e701782fe98fd3bd21ae18c19c80e1190e182d39b2515,
                0xf676b909c7003380070f8a140029aab173d26bfe98380001,
                0xc430a0077dc300b1105b28200089000c5cd8b0c5c37523ac]))))
          (.node
            (.node
              (.leaf 8102 (packHex 0 [
                0xa000000000073a47b840d1f9df45d5,
                0x4ed36ee42c66e88d48e90100000000000000220d7fd4f92d,
                0x15ead3dbc2c0ec8059558c0c0461c27388e9239c3c90001c,
                0x3c4040019c127d467509a05ac105000320cf37f9f0c7a5b8]))
              (.leaf 8103 (packHex 0 [
                0xa000000000006e7bb321b935b64631,
                0x16acd4a31c449847e2e10100000000000000054873967157,
                0xdcd3e3062b40ab0034080c0c028ba89e846c139612200012,
                0xd440602f38ae7512ee1a14ed810500024274e5a838d5097e])))
            (.node
              (.leaf 8104 (packHex 0 [
                0x1400000000000279f407b97b6fa3ec0,
                0x71fe43228833702c8258e200000000000000027f38f3cbf6,
                0xae31da54f140880023750c180119cf3cbbfd004a8bc8000e,
                0x1c40c0042663f95b1ef23249c10a00038cef85df8c04a996]))
              (.leaf 8105 (packHex 0 [
                0xa000000000000c45634abda2fbb7ae,
                0xbea207e22829281eb020e10000000000000000b17dc70249,
                0xbf1fed93b24071801a558a0c00407462b56a83614248000b,
                0x4c406003046ba3b3fafd1e1041050034f4625ab16c7e6200])))))
        (.node
          (.node
            (.node
              (.leaf 8106 (packHex 0 [
                0xa0000000000002,
                0x6c33dcc9e059b77623513f61e4225016a5f8e12d37ce3e78,
                0x208fddc15300620014a70a0c006e57d1bcf6a526eeb80009,
                0x6840600189b3b9d694ad2292410500047cf78ba093e796d6]))
              (.leaf 8107 0x26cf838e14c4e6b4a))
            (.node
              (.leaf 8108 (packHex 0 [
                0x8097ab51fd5fd2c38939c02700070,
                0x985060012b9f25d2cd9e2e83c1050002e0642d542dcb1374]))
              (.leaf 8109 (packHex 0 [
                0xa0000000000000,
                0x180e642dffdd4d0d961457616c16e00b8680e11f45a6b8b9,
                0xb328ad40c18047000c078a0c00ea1921021680f55c300006,
                0x44306001597f46068d8cd74e010500029a709fed6ea4613e]))))
          (.node
            (.node
              (.leaf 8110 (packHex 0 [
                0xc00000000006b11,
                0x6e26ca6c71e8c9f582a97e43067b88f1ee10140000000000,
                0x84c8658e7e65e156dc3e98c149009ab88c107532a1b6a,
                0x6f9c5f8b0f8041000a740a0c004f4473e052f9a181500005,
                0xa430600100fac706160ab486410600025fc91bc1c27ddb6a]))
              (.leaf 8111 0xce0282835a111d9a2))
            (.node
              (.leaf 8112 (packHex 0 [
                0xc00000000012321,
                0xcd53a246b63e71d31011a639453586368e90140000000000,
                0x9b957cb1e35f13673cb20ec1128072320c10504e65f75,
                0x84a515433000388008328a0c0029ac1386fc1363d6900004,
                0xb4306000b7e6608d001132c44106000450f7840280fca11e]))
              (.leaf 8113 (packHex 0 [
                0x4000000000000007b2a8a367bbb539f8013720720029f,
                0x860200132bcdb2db2bdc7a7c1020003797d6b48353c3672]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8114 (packHex 0 [
                0x8000000000000dc6e20766df,
                0x7e91539a69818890a200777ec3810003b1390edafb628b80]))
              (.leaf 8115 (packHex 0 [
                0xc000000000008ed,
                0x305400f24fa5a8d59bee522f43fc83fa450e140000000000,
                0x17eeafe561ee1aa68b82d0c0db804ebf8c101b0cdb4a5,
                0x20880eb449802f0006170a0c007caad0e7fe20cd63b80003,
                0xc43060000596076a87740d0c41060002a0aff8007ed94f36])))
            (.node
              (.leaf 8116 (packHex 0 [
                0x400000,
                0x1067727d8e241dce29ad1babb1661d841bf8707040,
                0x3f47013cd2010e080001c418400033e4e778b2d0c2baa]))
              (.leaf 8117 0x200043aefc28c2606eee4)))
          (.node
            (.node
              (.leaf 8118 (packHex 0 [
                0x180000000000,
                0x7da9ba4d60784953901ecd3b45106680586b31c28000000,
                0x10244032bb621e5329db27816e00744118202270c,
                0xe4ddb9109774840004c6880c00801bb095232be704b80003,
                0x203060014c12c08ee954c3ca81060006199b6368ce654cdc]))
              (.leaf 8119 (packHex 0 [
                0x80000000000001c2ca2f9f9a,
                0x7dfbf3e49f4863067e038ef238100058873d0cba82bd60c])))
            (.node
              (.leaf 8120 (packHex 0 [
                0x180000000000,
                0xf04adae1a6735e769237beb44a05a5047a241c28000000,
                0xf81143e403c47e90019fe814900618c18203cd2c,
                0xdb6773922709f9000426880c000189c5b9c52c2668080002,
                0xd03060063d882b79426f70c5c08600026bf5611094a900ce]))
              (.leaf 8121 (packHex 0 [
                0x20,
                0x2bd5d3f8f433bf953800062c20100042070eb81afef4aa4])))))
        (.node
          (.node
            (.node
              (.leaf 8122 0x3d422466812697dc6)
              (.leaf 8123 (packHex 0 [
                0x10000000000000174993ce,
                0xdefc1df678ab1ef056a02a1fa3010002013046f2ce9c2010])))
            (.node
              (.leaf 8124 (packHex 0 [
                0xc00000000000079ddcf1b21953fe1,
                0xc472335e1f8244818e210e1002bd9bae070d8ba1ce68001a,
                0xc408012cc819ac6ca1cea4c40860007c614faa3988d294e]))
              (.leaf 8125 (packHex 0 [
                0x20000000000000002c435c,
                0x476b971fc8d92bf020e00868e3020004d10567b2d0349ad4]))))
          (.node
            (.node
              (.leaf 8126 (packHex 0 [
                0x400000000000001494c1c745e3466fee3f42205f401f2,
                0x3c60200123030a1cbdb0d2f7c1020002eb6dc17ff8117b54]))
              (.leaf 8127 (packHex 0 [
                0x200000,
                0x8fc73bb6a8fbd3bbdcb3ddf0e40fc009d5587020,
                0xe5cb8504abf8770d400010c1820003da7f10bb5d729c34])))
            (.node
              (.leaf 8128 (packHex 0 [
                0x118b96,
                0x9ea334da100e04200fa0026f82810008245d539f1df4d196]))
              (.leaf 8129 0x6f4c5a65cdcadd486))))))

/-- Kernel-checked Algorithm 1 certificate for `8066 ≤ b ≤ 8129`. -/
theorem certChunk_126_ok : ∃ node : CertNode, verifyNode node 8066 8129 = true :=
  ⟨certChunk_126, by decide⟩

end Papers.arxiv_2406_06191

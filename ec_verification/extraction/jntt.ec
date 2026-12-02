require import AllCore IntDiv CoreMap List Distr.

from Jasmin require import JModel_x86.

import SLH64.

require import Array128 Array256 WArray512.

abbrev zetas =
((Array128.of_list witness)
[(W32.of_int 1290168); (W32.of_int (-2064267850)); (W32.of_int (-966335387));
(W32.of_int (-51606696)); (W32.of_int (-886345008)); (W32.of_int 812805467);
(W32.of_int (-1847519726)); (W32.of_int 1094061961); (W32.of_int 1370157786);
(W32.of_int (-1819136043)); (W32.of_int 249002310); (W32.of_int 1028263423);
(W32.of_int (-700560901)); (W32.of_int (-89021551)); (W32.of_int 734105255);
(W32.of_int (-2042335004)); (W32.of_int 381889553);
(W32.of_int (-1137927652)); (W32.of_int 1727534158); (W32.of_int 1904287092);
(W32.of_int (-365117376)); (W32.of_int 72249375); (W32.of_int (-1404992305));
(W32.of_int 1719793153); (W32.of_int 1839778722); (W32.of_int (-1593356746));
(W32.of_int 690239563); (W32.of_int (-576704830));
(W32.of_int (-1207596692)); (W32.of_int (-580575332));
(W32.of_int (-1748176835)); (W32.of_int 1059227441); (W32.of_int 372858381);
(W32.of_int 427045412); (W32.of_int (-98052722)); (W32.of_int (-2029433330));
(W32.of_int 1544330386); (W32.of_int (-1322421591));
(W32.of_int (-1357256111)); (W32.of_int (-1643673275));
(W32.of_int 838608815); (W32.of_int (-1744306333));
(W32.of_int (-1052776603)); (W32.of_int 815385801);
(W32.of_int (-598637676)); (W32.of_int 42575525); (W32.of_int 1703020977);
(W32.of_int (-1824296712)); (W32.of_int (-1303069080));
(W32.of_int 1851390229); (W32.of_int 1041165097); (W32.of_int 583155668);
(W32.of_int 1855260731); (W32.of_int (-594767174)); (W32.of_int 1979116802);
(W32.of_int (-1195985185)); (W32.of_int (-879894171));
(W32.of_int (-918599193)); (W32.of_int 1910737929); (W32.of_int 836028480);
(W32.of_int (-1103093132)); (W32.of_int (-282546662));
(W32.of_int 1583035408); (W32.of_int 1174052340); (W32.of_int 21932846);
(W32.of_int (-732815086)); (W32.of_int 752167598); (W32.of_int (-877313836));
(W32.of_int 2112004045); (W32.of_int 932791035); (W32.of_int (-1343064270));
(W32.of_int 1419184148); (W32.of_int 1817845876); (W32.of_int (-860541660));
(W32.of_int (-61928035)); (W32.of_int 300609006); (W32.of_int 975366560);
(W32.of_int (-1513366367)); (W32.of_int (-405112565));
(W32.of_int (-359956706)); (W32.of_int (-2097812202));
(W32.of_int 2130066389); (W32.of_int (-696690399));
(W32.of_int (-1986857805)); (W32.of_int (-1912028096));
(W32.of_int 1228239371); (W32.of_int 1884934581); (W32.of_int (-828287474));
(W32.of_int 1211467195); (W32.of_int (-1317260921));
(W32.of_int (-1150829326)); (W32.of_int (-1214047529));
(W32.of_int 945692709); (W32.of_int (-1279846067)); (W32.of_int 345764865);
(W32.of_int 826997308); (W32.of_int 2043625172); (W32.of_int (-1330162596));
(W32.of_int (-1666896289)); (W32.of_int (-140628247));
(W32.of_int 483812778); (W32.of_int (-1006330577));
(W32.of_int (-1598517416)); (W32.of_int 2122325384); (W32.of_int 1371447954);
(W32.of_int 411563403); (W32.of_int (-717333077)); (W32.of_int 976656727);
(W32.of_int (-1586905909)); (W32.of_int 723783916);
(W32.of_int (-1113414471)); (W32.of_int (-948273043));
(W32.of_int (-677337888)); (W32.of_int 1408862808); (W32.of_int 519937465);
(W32.of_int 1323711759); (W32.of_int 1474661346); (W32.of_int (-1521107372));
(W32.of_int (-714752743)); (W32.of_int 1143088323);
(W32.of_int (-2073299022)); (W32.of_int 1563682897);
(W32.of_int (-1877193576)); (W32.of_int 1327582262);
(W32.of_int (-1572714068)); (W32.of_int (-508325958));
(W32.of_int 1141798155); (W32.of_int (-1515946702))]).

module M = {
  proc plantard_mul_reduce (a:W16.t, b:W32.t) : W16.t = {
    var r:W16.t;
    var ad:W32.t;
    var bd:W32.t;
    var temp:W32.t;
    var result:W32.t;
    ad <- (sigextu32 a);
    bd <- b;
    temp <- (ad * bd);
    temp <- (temp `|>>` (W8.of_int 16));
    result <- temp;
    result <- (result + (W32.of_int (1 `<<` 3)));
    result <- (result * (W32.of_int 3329));
    result <- (result `|>>` (W8.of_int 16));
    r <- (truncateu16 result);
    return r;
  }
  proc ntt_1 (rp:W16.t Array256.t) : W16.t Array256.t = {
    var zeta_temp:W32.t Array128.t;
    var len:W64.t;
    var k:W64.t;
    var start:W64.t;
    var zeta_0:W32.t;
    var j:W64.t;
    var cmp:W64.t;
    var offset:W64.t;
    var t:W16.t;
    var a_j:W16.t;
    var a_jlen:W16.t;
    zeta_temp <- witness;
    zeta_temp <- zetas;
    len <- (W64.of_int (1 `<<` 7));
    k <- (W64.of_int 0);
    start <- (W64.of_int 0);
    while ((start \ult (W64.of_int 256))) {
      k <- (k + (W64.of_int 1));
      zeta_0 <- zeta_temp.[(W64.to_uint k)];
      j <- start;
      cmp <- (start + len);
      while ((j \ult cmp)) {
        offset <- j;
        offset <- (offset + len);
        t <- rp.[(W64.to_uint offset)];
        t <@ plantard_mul_reduce (t, zeta_0);
        a_j <- rp.[(W64.to_uint j)];
        a_jlen <- a_j;
        a_jlen <- (a_jlen - t);
        rp.[(W64.to_uint offset)] <- a_jlen;
        t <- (t + a_j);
        rp.[(W64.to_uint j)] <- t;
        j <- (j + (W64.of_int 1));
      }
      start <- j;
      start <- (start + len);
    }
    return rp;
  }
  proc ntt_2 (rp:W16.t Array256.t) : W16.t Array256.t = {
    var zeta_temp:W32.t Array128.t;
    var len:W64.t;
    var k:W64.t;
    var start:W64.t;
    var zeta_0:W32.t;
    var j:W64.t;
    var cmp:W64.t;
    var offset:W64.t;
    var t:W16.t;
    var a_j:W16.t;
    var a_jlen:W16.t;
    zeta_temp <- witness;
    zeta_temp <- zetas;
    len <- (W64.of_int (1 `<<` 6));
    k <- (W64.of_int 1);
    start <- (W64.of_int 0);
    while ((start \ult (W64.of_int 256))) {
      k <- (k + (W64.of_int 1));
      zeta_0 <- zeta_temp.[(W64.to_uint k)];
      j <- start;
      cmp <- (start + len);
      while ((j \ult cmp)) {
        offset <- j;
        offset <- (offset + len);
        t <- rp.[(W64.to_uint offset)];
        t <@ plantard_mul_reduce (t, zeta_0);
        a_j <- rp.[(W64.to_uint j)];
        a_jlen <- a_j;
        a_jlen <- (a_jlen - t);
        rp.[(W64.to_uint offset)] <- a_jlen;
        t <- (t + a_j);
        rp.[(W64.to_uint j)] <- t;
        j <- (j + (W64.of_int 1));
      }
      start <- j;
      start <- (start + len);
    }
    return rp;
  }
  proc ntt_3 (rp:W16.t Array256.t) : W16.t Array256.t = {
    var zeta_temp:W32.t Array128.t;
    var len:W64.t;
    var k:W64.t;
    var start:W64.t;
    var zeta_0:W32.t;
    var j:W64.t;
    var cmp:W64.t;
    var offset:W64.t;
    var t:W16.t;
    var a_j:W16.t;
    var a_jlen:W16.t;
    zeta_temp <- witness;
    zeta_temp <- zetas;
    len <- (W64.of_int (1 `<<` 5));
    k <- (W64.of_int 3);
    start <- (W64.of_int 0);
    while ((start \ult (W64.of_int 256))) {
      k <- (k + (W64.of_int 1));
      zeta_0 <- zeta_temp.[(W64.to_uint k)];
      j <- start;
      cmp <- (start + len);
      while ((j \ult cmp)) {
        offset <- j;
        offset <- (offset + len);
        t <- rp.[(W64.to_uint offset)];
        t <@ plantard_mul_reduce (t, zeta_0);
        a_j <- rp.[(W64.to_uint j)];
        a_jlen <- a_j;
        a_jlen <- (a_jlen - t);
        rp.[(W64.to_uint offset)] <- a_jlen;
        t <- (t + a_j);
        rp.[(W64.to_uint j)] <- t;
        j <- (j + (W64.of_int 1));
      }
      start <- j;
      start <- (start + len);
    }
    return rp;
  }
  proc ntt_4 (rp:W16.t Array256.t) : W16.t Array256.t = {
    var zeta_temp:W32.t Array128.t;
    var len:W64.t;
    var k:W64.t;
    var start:W64.t;
    var zeta_0:W32.t;
    var j:W64.t;
    var cmp:W64.t;
    var offset:W64.t;
    var t:W16.t;
    var a_j:W16.t;
    var a_jlen:W16.t;
    zeta_temp <- witness;
    zeta_temp <- zetas;
    len <- (W64.of_int (1 `<<` 4));
    k <- (W64.of_int 7);
    start <- (W64.of_int 0);
    while ((start \ult (W64.of_int 256))) {
      k <- (k + (W64.of_int 1));
      zeta_0 <- zeta_temp.[(W64.to_uint k)];
      j <- start;
      cmp <- (start + len);
      while ((j \ult cmp)) {
        offset <- j;
        offset <- (offset + len);
        t <- rp.[(W64.to_uint offset)];
        t <@ plantard_mul_reduce (t, zeta_0);
        a_j <- rp.[(W64.to_uint j)];
        a_jlen <- a_j;
        a_jlen <- (a_jlen - t);
        rp.[(W64.to_uint offset)] <- a_jlen;
        t <- (t + a_j);
        rp.[(W64.to_uint j)] <- t;
        j <- (j + (W64.of_int 1));
      }
      start <- j;
      start <- (start + len);
    }
    return rp;
  }
  proc ntt_5 (rp:W16.t Array256.t) : W16.t Array256.t = {
    var zeta_temp:W32.t Array128.t;
    var len:W64.t;
    var k:W64.t;
    var start:W64.t;
    var zeta_0:W32.t;
    var j:W64.t;
    var cmp:W64.t;
    var offset:W64.t;
    var t:W16.t;
    var a_j:W16.t;
    var a_jlen:W16.t;
    zeta_temp <- witness;
    zeta_temp <- zetas;
    len <- (W64.of_int (1 `<<` 3));
    k <- (W64.of_int 15);
    start <- (W64.of_int 0);
    while ((start \ult (W64.of_int 256))) {
      k <- (k + (W64.of_int 1));
      zeta_0 <- zeta_temp.[(W64.to_uint k)];
      j <- start;
      cmp <- (start + len);
      while ((j \ult cmp)) {
        offset <- j;
        offset <- (offset + len);
        t <- rp.[(W64.to_uint offset)];
        t <@ plantard_mul_reduce (t, zeta_0);
        a_j <- rp.[(W64.to_uint j)];
        a_jlen <- a_j;
        a_jlen <- (a_jlen - t);
        rp.[(W64.to_uint offset)] <- a_jlen;
        t <- (t + a_j);
        rp.[(W64.to_uint j)] <- t;
        j <- (j + (W64.of_int 1));
      }
      start <- j;
      start <- (start + len);
    }
    return rp;
  }
  proc ntt_6 (rp:W16.t Array256.t) : W16.t Array256.t = {
    var zeta_temp:W32.t Array128.t;
    var len:W64.t;
    var k:W64.t;
    var start:W64.t;
    var zeta_0:W32.t;
    var j:W64.t;
    var cmp:W64.t;
    var offset:W64.t;
    var t:W16.t;
    var a_j:W16.t;
    var a_jlen:W16.t;
    zeta_temp <- witness;
    zeta_temp <- zetas;
    len <- (W64.of_int (1 `<<` 2));
    k <- (W64.of_int 31);
    start <- (W64.of_int 0);
    while ((start \ult (W64.of_int 256))) {
      k <- (k + (W64.of_int 1));
      zeta_0 <- zeta_temp.[(W64.to_uint k)];
      j <- start;
      cmp <- (start + len);
      while ((j \ult cmp)) {
        offset <- j;
        offset <- (offset + len);
        t <- rp.[(W64.to_uint offset)];
        t <@ plantard_mul_reduce (t, zeta_0);
        a_j <- rp.[(W64.to_uint j)];
        a_jlen <- a_j;
        a_jlen <- (a_jlen - t);
        rp.[(W64.to_uint offset)] <- a_jlen;
        t <- (t + a_j);
        rp.[(W64.to_uint j)] <- t;
        j <- (j + (W64.of_int 1));
      }
      start <- j;
      start <- (start + len);
    }
    return rp;
  }
  proc ntt_7 (rp:W16.t Array256.t) : W16.t Array256.t = {
    var zeta_temp:W32.t Array128.t;
    var len:W64.t;
    var k:W64.t;
    var start:W64.t;
    var zeta_0:W32.t;
    var j:W64.t;
    var cmp:W64.t;
    var offset:W64.t;
    var t:W16.t;
    var a_j:W16.t;
    var a_jlen:W16.t;
    zeta_temp <- witness;
    zeta_temp <- zetas;
    len <- (W64.of_int (1 `<<` 1));
    k <- (W64.of_int 63);
    start <- (W64.of_int 0);
    while ((start \ult (W64.of_int 256))) {
      k <- (k + (W64.of_int 1));
      zeta_0 <- zeta_temp.[(W64.to_uint k)];
      j <- start;
      cmp <- (start + len);
      while ((j \ult cmp)) {
        offset <- j;
        offset <- (offset + len);
        t <- rp.[(W64.to_uint offset)];
        t <@ plantard_mul_reduce (t, zeta_0);
        a_j <- rp.[(W64.to_uint j)];
        a_jlen <- a_j;
        a_jlen <- (a_jlen - t);
        rp.[(W64.to_uint offset)] <- a_jlen;
        t <- (t + a_j);
        rp.[(W64.to_uint j)] <- t;
        j <- (j + (W64.of_int 1));
      }
      start <- j;
      start <- (start + len);
    }
    return rp;
  }
  proc ntt (rp:W16.t Array256.t) : W16.t Array256.t = {
    
    rp <@ ntt_1 (rp);
    rp <@ ntt_2 (rp);
    rp <@ ntt_3 (rp);
    rp <@ ntt_4 (rp);
    rp <@ ntt_5 (rp);
    rp <@ ntt_6 (rp);
    rp <@ ntt_7 (rp);
    return rp;
  }
  proc invntt_1 (rp:W16.t Array256.t) : W16.t Array256.t = {
    var zeta_temp:W32.t Array128.t;
    var len:W64.t;
    var k:W64.t;
    var start:W64.t;
    var zeta_0:W32.t;
    var j:W64.t;
    var cmp:W64.t;
    var offset:W64.t;
    var a_jlen:W16.t;
    var a_j:W16.t;
    var t:W16.t;
    zeta_temp <- witness;
    zeta_temp <- zetas;
    len <- (W64.of_int (2 `<<` 0));
    k <- (W64.of_int 127);
    start <- (W64.of_int 0);
    while ((start \ult (W64.of_int 256))) {
      zeta_0 <- zeta_temp.[(W64.to_uint k)];
      zeta_0 <- (- zeta_0);
      k <- (k - (W64.of_int 1));
      j <- start;
      cmp <- (start + len);
      while ((j \ult cmp)) {
        offset <- j;
        offset <- (offset + len);
        a_jlen <- rp.[(W64.to_uint offset)];
        a_j <- rp.[(W64.to_uint j)];
        t <- a_j;
        t <- (t + a_jlen);
        rp.[(W64.to_uint j)] <- t;
        a_jlen <- a_j;
        a_jlen <- (a_jlen - rp.[(W64.to_uint offset)]);
        a_jlen <@ plantard_mul_reduce (a_jlen, zeta_0);
        rp.[(W64.to_uint offset)] <- a_jlen;
        j <- (j + (W64.of_int 1));
      }
      start <- j;
      start <- (start + len);
    }
    return rp;
  }
  proc invntt_2 (rp:W16.t Array256.t) : W16.t Array256.t = {
    var zeta_temp:W32.t Array128.t;
    var len:W64.t;
    var k:W64.t;
    var start:W64.t;
    var zeta_0:W32.t;
    var j:W64.t;
    var cmp:W64.t;
    var offset:W64.t;
    var a_jlen:W16.t;
    var a_j:W16.t;
    var t:W16.t;
    zeta_temp <- witness;
    zeta_temp <- zetas;
    len <- (W64.of_int (2 `<<` 1));
    k <- (W64.of_int 63);
    start <- (W64.of_int 0);
    while ((start \ult (W64.of_int 256))) {
      zeta_0 <- zeta_temp.[(W64.to_uint k)];
      zeta_0 <- (- zeta_0);
      k <- (k - (W64.of_int 1));
      j <- start;
      cmp <- (start + len);
      while ((j \ult cmp)) {
        offset <- j;
        offset <- (offset + len);
        a_jlen <- rp.[(W64.to_uint offset)];
        a_j <- rp.[(W64.to_uint j)];
        t <- a_j;
        t <- (t + a_jlen);
        rp.[(W64.to_uint j)] <- t;
        a_jlen <- a_j;
        a_jlen <- (a_jlen - rp.[(W64.to_uint offset)]);
        a_jlen <@ plantard_mul_reduce (a_jlen, zeta_0);
        rp.[(W64.to_uint offset)] <- a_jlen;
        j <- (j + (W64.of_int 1));
      }
      start <- j;
      start <- (start + len);
    }
    return rp;
  }
  proc invntt_3 (rp:W16.t Array256.t) : W16.t Array256.t = {
    var zeta_temp:W32.t Array128.t;
    var zeta_reduce:W32.t;
    var len:W64.t;
    var k:W64.t;
    var start:W64.t;
    var zeta_0:W32.t;
    var j:W64.t;
    var cmp:W64.t;
    var offset:W64.t;
    var a_jlen:W16.t;
    var a_j:W16.t;
    var t:W16.t;
    zeta_temp <- witness;
    zeta_temp <- zetas;
    zeta_reduce <- zeta_temp.[0];
    len <- (W64.of_int (2 `<<` 2));
    k <- (W64.of_int 31);
    start <- (W64.of_int 0);
    while ((start \ult (W64.of_int 256))) {
      zeta_0 <- zeta_temp.[(W64.to_uint k)];
      zeta_0 <- (- zeta_0);
      k <- (k - (W64.of_int 1));
      j <- start;
      cmp <- (start + len);
      while ((j \ult cmp)) {
        offset <- j;
        offset <- (offset + len);
        a_jlen <- rp.[(W64.to_uint offset)];
        a_j <- rp.[(W64.to_uint j)];
        t <- a_j;
        t <- (t + a_jlen);
        t <@ plantard_mul_reduce (t, zeta_reduce);
        rp.[(W64.to_uint j)] <- t;
        a_jlen <- a_j;
        a_jlen <- (a_jlen - rp.[(W64.to_uint offset)]);
        a_jlen <@ plantard_mul_reduce (a_jlen, zeta_0);
        rp.[(W64.to_uint offset)] <- a_jlen;
        j <- (j + (W64.of_int 1));
      }
      start <- j;
      start <- (start + len);
    }
    return rp;
  }
  proc invntt_4 (rp:W16.t Array256.t) : W16.t Array256.t = {
    var zeta_temp:W32.t Array128.t;
    var len:W64.t;
    var k:W64.t;
    var start:W64.t;
    var zeta_0:W32.t;
    var j:W64.t;
    var cmp:W64.t;
    var offset:W64.t;
    var a_jlen:W16.t;
    var a_j:W16.t;
    var t:W16.t;
    zeta_temp <- witness;
    zeta_temp <- zetas;
    len <- (W64.of_int (2 `<<` 3));
    k <- (W64.of_int 15);
    start <- (W64.of_int 0);
    while ((start \ult (W64.of_int 256))) {
      zeta_0 <- zeta_temp.[(W64.to_uint k)];
      zeta_0 <- (- zeta_0);
      k <- (k - (W64.of_int 1));
      j <- start;
      cmp <- (start + len);
      while ((j \ult cmp)) {
        offset <- j;
        offset <- (offset + len);
        a_jlen <- rp.[(W64.to_uint offset)];
        a_j <- rp.[(W64.to_uint j)];
        t <- a_j;
        t <- (t + a_jlen);
        rp.[(W64.to_uint j)] <- t;
        a_jlen <- a_j;
        a_jlen <- (a_jlen - rp.[(W64.to_uint offset)]);
        a_jlen <@ plantard_mul_reduce (a_jlen, zeta_0);
        rp.[(W64.to_uint offset)] <- a_jlen;
        j <- (j + (W64.of_int 1));
      }
      start <- j;
      start <- (start + len);
    }
    return rp;
  }
  proc invntt_5 (rp:W16.t Array256.t) : W16.t Array256.t = {
    var zeta_temp:W32.t Array128.t;
    var len:W64.t;
    var k:W64.t;
    var start:W64.t;
    var zeta_0:W32.t;
    var j:W64.t;
    var cmp:W64.t;
    var offset:W64.t;
    var a_jlen:W16.t;
    var a_j:W16.t;
    var t:W16.t;
    zeta_temp <- witness;
    zeta_temp <- zetas;
    len <- (W64.of_int (2 `<<` 4));
    k <- (W64.of_int 7);
    start <- (W64.of_int 0);
    while ((start \ult (W64.of_int 256))) {
      zeta_0 <- zeta_temp.[(W64.to_uint k)];
      zeta_0 <- (- zeta_0);
      k <- (k - (W64.of_int 1));
      j <- start;
      cmp <- (start + len);
      while ((j \ult cmp)) {
        offset <- j;
        offset <- (offset + len);
        a_jlen <- rp.[(W64.to_uint offset)];
        a_j <- rp.[(W64.to_uint j)];
        t <- a_j;
        t <- (t + a_jlen);
        rp.[(W64.to_uint j)] <- t;
        a_jlen <- a_j;
        a_jlen <- (a_jlen - rp.[(W64.to_uint offset)]);
        a_jlen <@ plantard_mul_reduce (a_jlen, zeta_0);
        rp.[(W64.to_uint offset)] <- a_jlen;
        j <- (j + (W64.of_int 1));
      }
      start <- j;
      start <- (start + len);
    }
    return rp;
  }
  proc invntt_6 (rp:W16.t Array256.t) : W16.t Array256.t = {
    var zeta_temp:W32.t Array128.t;
    var len:W64.t;
    var k:W64.t;
    var start:W64.t;
    var zeta_0:W32.t;
    var j:W64.t;
    var cmp:W64.t;
    var offset:W64.t;
    var a_jlen:W16.t;
    var a_j:W16.t;
    var t:W16.t;
    zeta_temp <- witness;
    zeta_temp <- zetas;
    len <- (W64.of_int (2 `<<` 5));
    k <- (W64.of_int 3);
    start <- (W64.of_int 0);
    while ((start \ult (W64.of_int 256))) {
      zeta_0 <- zeta_temp.[(W64.to_uint k)];
      zeta_0 <- (- zeta_0);
      k <- (k - (W64.of_int 1));
      j <- start;
      cmp <- (start + len);
      while ((j \ult cmp)) {
        offset <- j;
        offset <- (offset + len);
        a_jlen <- rp.[(W64.to_uint offset)];
        a_j <- rp.[(W64.to_uint j)];
        t <- a_j;
        t <- (t + a_jlen);
        rp.[(W64.to_uint j)] <- t;
        a_jlen <- a_j;
        a_jlen <- (a_jlen - rp.[(W64.to_uint offset)]);
        a_jlen <@ plantard_mul_reduce (a_jlen, zeta_0);
        rp.[(W64.to_uint offset)] <- a_jlen;
        j <- (j + (W64.of_int 1));
      }
      start <- j;
      start <- (start + len);
    }
    return rp;
  }
  proc invntt_7 (rp:W16.t Array256.t) : W16.t Array256.t = {
    var zeta_temp:W32.t Array128.t;
    var len:W64.t;
    var k:W64.t;
    var start:W64.t;
    var zeta_0:W32.t;
    var j:W64.t;
    var cmp:W64.t;
    var offset:W64.t;
    var a_jlen:W16.t;
    var a_j:W16.t;
    var t:W16.t;
    zeta_temp <- witness;
    zeta_temp <- zetas;
    len <- (W64.of_int (2 `<<` 6));
    k <- (W64.of_int 1);
    start <- (W64.of_int 0);
    while ((start \ult (W64.of_int 256))) {
      zeta_0 <- zeta_temp.[(W64.to_uint k)];
      zeta_0 <- (- zeta_0);
      k <- (k - (W64.of_int 1));
      j <- start;
      cmp <- (start + len);
      while ((j \ult cmp)) {
        offset <- j;
        offset <- (offset + len);
        a_jlen <- rp.[(W64.to_uint offset)];
        a_j <- rp.[(W64.to_uint j)];
        t <- a_j;
        t <- (t + a_jlen);
        rp.[(W64.to_uint j)] <- t;
        a_jlen <- a_j;
        a_jlen <- (a_jlen - rp.[(W64.to_uint offset)]);
        a_jlen <@ plantard_mul_reduce (a_jlen, zeta_0);
        rp.[(W64.to_uint offset)] <- a_jlen;
        j <- (j + (W64.of_int 1));
      }
      start <- j;
      start <- (start + len);
    }
    return rp;
  }
  proc ntt_scale (rp:W16.t Array256.t) : W16.t Array256.t = {
    var zeta_ninv:W32.t;
    var j:int;
    var t:W16.t;
    zeta_ninv <- (W32.of_int (- 33544352));
    j <- 0;
    while ((j < 256)) {
      t <- rp.[j];
      t <@ plantard_mul_reduce (t, zeta_ninv);
      rp.[j] <- t;
      j <- (j + 1);
    }
    return rp;
  }
  proc invntt (rp:W16.t Array256.t) : W16.t Array256.t = {
    
    rp <@ invntt_1 (rp);
    rp <@ invntt_2 (rp);
    rp <@ invntt_3 (rp);
    rp <@ invntt_4 (rp);
    rp <@ invntt_5 (rp);
    rp <@ invntt_6 (rp);
    rp <@ invntt_7 (rp);
    rp <@ ntt_scale (rp);
    return rp;
  }
}.

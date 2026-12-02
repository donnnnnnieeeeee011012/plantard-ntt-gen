	.att_syntax
	.text
	.p2align	5
	.global	_invntt
	.global	invntt
	.global	_ntt
	.global	ntt
_invntt:
invntt:
	movq	%rsp, %rax
	leaq	-32(%rsp), %rsp
	andq	$-8, %rsp
	movq	%rbx, (%rsp)
	movq	%rbp, 8(%rsp)
	movq	%r12, 16(%rsp)
	movq	%rax, 24(%rsp)
	leaq	glob_data + 0(%rip), %rax
	movq	$0, %rcx
	movq	$2, %rdx
	jmp 	Linvntt$3
Linvntt$4:
	movq	$0, %r9
	jmp 	Linvntt$5
Linvntt$6:
	movw	(%rax,%rcx,2), %si
	incq	%rcx
	movq	%r9, %r8
	addq	%rdx, %r9
	jmp 	Linvntt$7
Linvntt$8:
	movq	%r8, %r10
	addq	%rdx, %r10
	movw	(%rdi,%r10,2), %r11w
	movw	(%rdi,%r8,2), %bx
	movw	%r11w, %bp
	addw	%bx, %bp
	movswl	%bp, %r12d
	imull	$20159, %r12d, %r12d
	sarl	$26, %r12d
	imull	$3329, %r12d, %r12d
	subw	%r12w, %bp
	movw	%bp, (%rdi,%r8,2)
	subw	%r11w, %bx
	movswl	%bx, %r11d
	movswl	%si, %ebx
	imull	%ebx, %r11d
	imull	$62209, %r11d, %ebx
	shll	$16, %ebx
	sarl	$16, %ebx
	imull	$3329, %ebx, %ebx
	subl	%ebx, %r11d
	sarl	$16, %r11d
	movw	%r11w, (%rdi,%r10,2)
	incq	%r8
Linvntt$7:
	cmpq	%r9, %r8
	jb  	Linvntt$8
	movq	%r8, %r9
	addq	%rdx, %r9
Linvntt$5:
	cmpq	$256, %r9
	jb  	Linvntt$6
	shlq	$1, %rdx
Linvntt$3:
	cmpq	$128, %rdx
	jbe 	Linvntt$4
	movw	254(%rax), %ax
	movq	$0, %rcx
	jmp 	Linvntt$1
Linvntt$2:
	movw	(%rdi,%rcx,2), %dx
	movswl	%dx, %edx
	movswl	%ax, %esi
	imull	%esi, %edx
	imull	$62209, %edx, %esi
	shll	$16, %esi
	sarl	$16, %esi
	imull	$3329, %esi, %esi
	subl	%esi, %edx
	sarl	$16, %edx
	movw	%dx, (%rdi,%rcx,2)
	incq	%rcx
Linvntt$1:
	cmpq	$256, %rcx
	jb  	Linvntt$2
	movq	(%rsp), %rbx
	movq	8(%rsp), %rbp
	movq	16(%rsp), %r12
	movq	24(%rsp), %rsp
	ret
_ntt:
ntt:
	movq	%rsp, %rax
	leaq	-24(%rsp), %rsp
	andq	$-8, %rsp
	movq	%rbx, (%rsp)
	movq	%rbp, 8(%rsp)
	movq	%rax, 16(%rsp)
	leaq	glob_data + 256(%rip), %rax
	movq	$0, %rcx
	movq	$128, %rdx
	jmp 	Lntt$3
Lntt$4:
	movq	$0, %r9
	jmp 	Lntt$5
Lntt$6:
	incq	%rcx
	movw	(%rax,%rcx,2), %si
	movq	%r9, %r8
	addq	%rdx, %r9
	jmp 	Lntt$7
Lntt$8:
	movq	%r8, %r10
	addq	%rdx, %r10
	movw	(%rdi,%r10,2), %r11w
	movswl	%r11w, %r11d
	movswl	%si, %ebx
	imull	%ebx, %r11d
	imull	$62209, %r11d, %ebx
	shll	$16, %ebx
	sarl	$16, %ebx
	imull	$3329, %ebx, %ebx
	subl	%ebx, %r11d
	sarl	$16, %r11d
	movw	(%rdi,%r8,2), %bx
	movw	%bx, %bp
	subw	%r11w, %bp
	movw	%bp, (%rdi,%r10,2)
	addw	%bx, %r11w
	movw	%r11w, (%rdi,%r8,2)
	incq	%r8
Lntt$7:
	cmpq	%r9, %r8
	jb  	Lntt$8
	movq	%r8, %r9
	addq	%rdx, %r9
Lntt$5:
	cmpq	$256, %r9
	jb  	Lntt$6
	shrq	$1, %rdx
Lntt$3:
	cmpq	$2, %rdx
	jnb 	Lntt$4
	movq	$0, %rax
	jmp 	Lntt$1
Lntt$2:
	movw	(%rdi,%rax,2), %cx
	movswl	%cx, %edx
	imull	$20159, %edx, %edx
	sarl	$26, %edx
	imull	$3329, %edx, %edx
	subw	%dx, %cx
	movw	%cx, (%rdi,%rax,2)
	incq	%rax
Lntt$1:
	cmpq	$256, %rax
	jb  	Lntt$2
	movq	(%rsp), %rbx
	movq	8(%rsp), %rbp
	movq	16(%rsp), %rsp
	ret
	.data
	.p2align	5
_glob_data:
glob_data:
G$jzetas_inv:
	.byte	-91
	.byte	6
	.byte	15
	.byte	7
	.byte	-76
	.byte	5
	.byte	67
	.byte	9
	.byte	34
	.byte	9
	.byte	29
	.byte	9
	.byte	52
	.byte	1
	.byte	108
	.byte	0
	.byte	35
	.byte	11
	.byte	102
	.byte	3
	.byte	86
	.byte	3
	.byte	-26
	.byte	5
	.byte	-25
	.byte	9
	.byte	-2
	.byte	4
	.byte	-6
	.byte	5
	.byte	-95
	.byte	4
	.byte	123
	.byte	6
	.byte	-93
	.byte	4
	.byte	37
	.byte	12
	.byte	106
	.byte	3
	.byte	55
	.byte	5
	.byte	63
	.byte	8
	.byte	-120
	.byte	0
	.byte	-65
	.byte	4
	.byte	-127
	.byte	11
	.byte	-71
	.byte	5
	.byte	5
	.byte	5
	.byte	-41
	.byte	7
	.byte	-97
	.byte	10
	.byte	-90
	.byte	10
	.byte	-72
	.byte	8
	.byte	-48
	.byte	9
	.byte	75
	.byte	0
	.byte	-100
	.byte	0
	.byte	-72
	.byte	11
	.byte	95
	.byte	11
	.byte	-92
	.byte	11
	.byte	104
	.byte	3
	.byte	125
	.byte	10
	.byte	54
	.byte	6
	.byte	-94
	.byte	8
	.byte	90
	.byte	2
	.byte	54
	.byte	7
	.byte	9
	.byte	3
	.byte	-109
	.byte	0
	.byte	122
	.byte	8
	.byte	-9
	.byte	9
	.byte	-10
	.byte	0
	.byte	-116
	.byte	6
	.byte	-37
	.byte	6
	.byte	-52
	.byte	1
	.byte	35
	.byte	1
	.byte	-21
	.byte	0
	.byte	80
	.byte	12
	.byte	-74
	.byte	10
	.byte	91
	.byte	11
	.byte	-104
	.byte	12
	.byte	-13
	.byte	6
	.byte	-102
	.byte	9
	.byte	-29
	.byte	4
	.byte	-74
	.byte	9
	.byte	-42
	.byte	10
	.byte	83
	.byte	11
	.byte	79
	.byte	4
	.byte	-5
	.byte	4
	.byte	92
	.byte	10
	.byte	41
	.byte	4
	.byte	65
	.byte	11
	.byte	-43
	.byte	2
	.byte	-28
	.byte	5
	.byte	64
	.byte	9
	.byte	-114
	.byte	1
	.byte	-73
	.byte	3
	.byte	-9
	.byte	0
	.byte	-115
	.byte	5
	.byte	-106
	.byte	12
	.byte	-61
	.byte	9
	.byte	15
	.byte	1
	.byte	90
	.byte	0
	.byte	85
	.byte	3
	.byte	68
	.byte	7
	.byte	-125
	.byte	12
	.byte	-118
	.byte	4
	.byte	82
	.byte	6
	.byte	-102
	.byte	2
	.byte	64
	.byte	1
	.byte	8
	.byte	0
	.byte	-3
	.byte	10
	.byte	8
	.byte	6
	.byte	26
	.byte	1
	.byte	46
	.byte	7
	.byte	13
	.byte	5
	.byte	10
	.byte	9
	.byte	40
	.byte	2
	.byte	117
	.byte	10
	.byte	58
	.byte	8
	.byte	35
	.byte	6
	.byte	-51
	.byte	0
	.byte	102
	.byte	11
	.byte	6
	.byte	6
	.byte	-95
	.byte	10
	.byte	37
	.byte	10
	.byte	8
	.byte	9
	.byte	-87
	.byte	2
	.byte	-126
	.byte	0
	.byte	66
	.byte	6
	.byte	79
	.byte	7
	.byte	61
	.byte	3
	.byte	-126
	.byte	11
	.byte	-7
	.byte	11
	.byte	45
	.byte	5
	.byte	-60
	.byte	10
	.byte	69
	.byte	7
	.byte	-62
	.byte	5
	.byte	-78
	.byte	4
	.byte	63
	.byte	9
	.byte	75
	.byte	12
	.byte	-40
	.byte	6
	.byte	-109
	.byte	10
	.byte	-85
	.byte	0
	.byte	55
	.byte	12
	.byte	-30
	.byte	11
	.byte	115
	.byte	7
	.byte	44
	.byte	7
	.byte	-19
	.byte	5
	.byte	103
	.byte	1
	.byte	-10
	.byte	2
	.byte	-95
	.byte	5
G$jzetas:
	.byte	-19
	.byte	8
	.byte	11
	.byte	10
	.byte	-102
	.byte	11
	.byte	20
	.byte	7
	.byte	-43
	.byte	5
	.byte	-114
	.byte	5
	.byte	31
	.byte	1
	.byte	-54
	.byte	0
	.byte	86
	.byte	12
	.byte	110
	.byte	2
	.byte	41
	.byte	6
	.byte	-74
	.byte	0
	.byte	-62
	.byte	3
	.byte	79
	.byte	8
	.byte	63
	.byte	7
	.byte	-68
	.byte	5
	.byte	61
	.byte	2
	.byte	-44
	.byte	7
	.byte	8
	.byte	1
	.byte	127
	.byte	1
	.byte	-60
	.byte	9
	.byte	-78
	.byte	5
	.byte	-65
	.byte	6
	.byte	127
	.byte	12
	.byte	88
	.byte	10
	.byte	-7
	.byte	3
	.byte	-36
	.byte	2
	.byte	96
	.byte	2
	.byte	-5
	.byte	6
	.byte	-101
	.byte	1
	.byte	52
	.byte	12
	.byte	-34
	.byte	6
	.byte	-57
	.byte	4
	.byte	-116
	.byte	2
	.byte	-39
	.byte	10
	.byte	-9
	.byte	3
	.byte	-12
	.byte	7
	.byte	-45
	.byte	5
	.byte	-25
	.byte	11
	.byte	-7
	.byte	6
	.byte	4
	.byte	2
	.byte	-7
	.byte	12
	.byte	-63
	.byte	11
	.byte	103
	.byte	10
	.byte	-81
	.byte	6
	.byte	119
	.byte	8
	.byte	126
	.byte	0
	.byte	-67
	.byte	5
	.byte	-84
	.byte	9
	.byte	-89
	.byte	12
	.byte	-14
	.byte	11
	.byte	62
	.byte	3
	.byte	107
	.byte	0
	.byte	116
	.byte	7
	.byte	10
	.byte	12
	.byte	74
	.byte	9
	.byte	115
	.byte	11
	.byte	-63
	.byte	3
	.byte	29
	.byte	7
	.byte	44
	.byte	10
	.byte	-64
	.byte	1
	.byte	-40
	.byte	8
	.byte	-91
	.byte	2
	.byte	6
	.byte	8
	.byte	-78
	.byte	8
	.byte	-82
	.byte	1
	.byte	43
	.byte	2
	.byte	75
	.byte	3
	.byte	30
	.byte	8
	.byte	103
	.byte	3
	.byte	14
	.byte	6
	.byte	105
	.byte	0
	.byte	-90
	.byte	1
	.byte	75
	.byte	2
	.byte	-79
	.byte	0
	.byte	22
	.byte	12
	.byte	-34
	.byte	11
	.byte	53
	.byte	11
	.byte	38
	.byte	6
	.byte	117
	.byte	6
	.byte	11
	.byte	12
	.byte	10
	.byte	3
	.byte	-121
	.byte	4
	.byte	110
	.byte	12
	.byte	-8
	.byte	9
	.byte	-53
	.byte	5
	.byte	-89
	.byte	10
	.byte	95
	.byte	4
	.byte	-53
	.byte	6
	.byte	-124
	.byte	2
	.byte	-103
	.byte	9
	.byte	93
	.byte	1
	.byte	-94
	.byte	1
	.byte	73
	.byte	1
	.byte	101
	.byte	12
	.byte	-74
	.byte	12
	.byte	49
	.byte	3
	.byte	73
	.byte	4
	.byte	91
	.byte	2
	.byte	98
	.byte	2
	.byte	42
	.byte	5
	.byte	-4
	.byte	7
	.byte	72
	.byte	7
	.byte	-128
	.byte	1
	.byte	66
	.byte	8
	.byte	121
	.byte	12
	.byte	-62
	.byte	4
	.byte	-54
	.byte	7
	.byte	-105
	.byte	9
	.byte	-36
	.byte	0
	.byte	94
	.byte	8
	.byte	-122
	.byte	6
	.byte	96
	.byte	8
	.byte	7
	.byte	7
	.byte	3
	.byte	8
	.byte	26
	.byte	3
	.byte	27
	.byte	7
	.byte	-85
	.byte	9
	.byte	-101
	.byte	9
	.byte	-34
	.byte	1
	.byte	-107
	.byte	12
	.byte	-51
	.byte	11
	.byte	-28
	.byte	3
	.byte	-33
	.byte	3
	.byte	-66
	.byte	3
	.byte	77
	.byte	7
	.byte	-14
	.byte	5
	.byte	92
	.byte	6

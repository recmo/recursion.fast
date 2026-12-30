"""Dense stack prototype, in K words before the existing tower conversion."""
from array import array
from dataclasses import dataclass
from math import ceil
from pathlib import Path
import sys


@dataclass
class Layout:
    blocks: int
    stream: int
    typed: int
    aligned: bool = False

    def __post_init__(self):
        # Keep a reusable dummy state after the final parent permutation.
        self.stride = (self.blocks+451+7)//8*8
        self.states = 150*self.stride
        self.x = self.states
        self.trace = self.x + 450*17
        self.sig = self.trace + self.stream
        self.data = self.sig + 597
        self.bits = self.data + self.typed
        self.total = self.bits + 4096
        if self.aligned:
            assert self.stride<=2560 and self.stream+597<=9*4096
            self.stride = 2560
            self.states = 150*2560
            self.x = 94*4096
            self.trace = 96*4096
            self.sig = self.trace + self.stream
            self.bits = 105*4096
            self.data = 106*4096
            self.total = self.data+self.typed

    def slot(self, seg, lane, r):
        return (25*seg+lane)*self.stride+min(r,self.stride-1)

    def verify(self):
        # Check the word placement and inverse on a unique label per word.
        # Each adjacent pair ultimately becomes one four-limb coefficient.
        bank = array('I',[0])*(ceil(self.total/65536)*65536)
        def address(i):
            column, off = divmod(i,65536)
            return (off//2*len(bank)//65536+column)*2+off%2
        for i in range(self.total):
            bank[address(i)] = i+1
        for i in range(self.total):
            assert bank[address(i)] == i+1
        assert self.slot(5,24,self.blocks+450)<self.x
        # 13 bit planes, 4 consecutive offsets per K word. Each subfield
        # limb holds two 13-bit groups; six bits per limb are unused.
        for j in range(13):
            for i in range(16384):
                w = self.bits+i//4
                bit = 32*((i//2)%2)+13*(i%2)+j
                assert w<self.total and bit<64
                assert (bit%32)%13==j
                assert 4*(w-self.bits)+2*(bit//32)+(bit%32)//13==i


def report(rows, reductions, aligned):
    for line,record in zip(rows,reductions,strict=True):
        name,q,pi,file,trace,blocks,*_ = line.split()
        path,cap,pivots,typed,terms = record.split()
        assert name+'.reduced'==path
        lay=Layout(int(blocks),(int(trace)+1)//8,int(typed),aligned)
        lay.verify()
        h,a,b,g,f,t=map(int,name.split('-'))
        public=ceil((512-g-f)/8) if t==2 else 0
        calls=ceil(a/5)+ceil(b/(128//h))-2 if t==2 else 0
        # One permutation per 136 bytes with key and final padding.
        # Four-way internal nodes have 160-byte keyed inputs.
        leaves0 = 12 if t==0 else 6
        leaves1 = 5 if t==0 else 8
        cap1=1<<(6-h%2)
        work = (leaves0*(1<<22)+leaves1*(1<<h)+
                2*(((1<<22)-64)//3+((1<<h)-cap1)//3)+(1<<g)+(1<<f))
        print(name,typed,terms,lay.stride,lay.states,lay.total,ceil(lay.total/4096),
              144*4096-lay.total,public,calls,work)


if __name__=='__main__':
    report(Path(sys.argv[1]).read_text().splitlines(),
           Path(sys.argv[2]).read_text().splitlines()[::3], "--aligned" in sys.argv)

#! /bin/bash

RESULTS="/home/root/results/CVM"

#for i in 4 8 16; do
for i in 4; do
  make clean
  #if [ $i -eq 4 ]; then
  #  ITERATIONS=440000
  #elif [ $i -eq 8 ]; then
  #  ITERATIONS=880000
  #elif [ $i -eq 16 ]; then
  #  ITERATIONS=1760000
  #fi
  ITERATIONS=110000
  for y in 1 2 3 4 5; do
    make XCFLAGS="-DMULTITHREAD=${i} -DUSE_FORK" ITERATIONS=${ITERATIONS}
    mkdir -p ${RESULTS}/${i}forks/${y}/
    cp run1.log run2.log ${RESULTS}/${i}forks/${y}/
  done
done

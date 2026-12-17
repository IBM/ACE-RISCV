#!/bin/bash
#
#
#M=${2}
#SMP=${3}
for m in 3G
do
    M=$m
    for s in {1..4}
    do
	SMP=$s
	echo "M ${M} and SMP ${SMP}"
        for i in {1..2}
        do
            echo -n "start $i "
            s=`date +%s`
            if [ "$1" = "cvm" ]; then
                o=`../run_linux_vm_qemu.sh -m=${M} -s=${SMP} --daemonize`
            else
                o=`../run_linux_vm_qemu_regular.sh -m=${M} -s=${SMP} --daemonize`
            fi
            port=`echo $o | head -n 1 | awk '{printf $3}'`
            while true
            do
                ssh -p $port -q -o ConnectTimeout=1 -o ConnectionAttempts=1 -o "StrictHostKeyChecking no" root@localhost exit
                retVal=$?
                if [ $retVal -eq 0 ]; then
                    break
                fi
                sleep 1
            done
            e=`date +%s`
            echo "Elapsed: $(($e-$s))"
            pkill qemu-system
            sleep 5
        done
    done
done
